import ObjectArrayCallbackTrace

/-!
Index order and uniqueness across the actual visit trace, including
holes, short-circuit exits and exceptional completions. Positions
count attempted slot visits, not just successful calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback
open Values

def traceAt : List Event → Nat → Option Event
  | [], _ => none
  | e::_, 0 => some e
  | _::es, n+1 => traceAt es n

variable {S : Type} {q : Loop S} {h : Heap S} {s : Progress} {pos : Nat}
  {out : Trail S} {e a b : Event} {j k : Nat}

theorem Visits.position (ok : Visits q h s pos out)
    (seen : traceAt out.events k = some e) :
    pos+k < q.length ∧ e.index = q.window.index (pos+k) := by
  induction ok generalizing k with
  | done => cases seen
  | stop valid tick finish =>
    cases k with
    | zero => cases seen; exact ⟨valid,tick_index tick⟩
    | succ => cases seen
  | @more p h s step u tail valid tick next visits ih =>
    cases k with
    | zero => cases seen; exact ⟨valid,tick_index tick⟩
    | succ k =>
      have same : p + Nat.succ k = p+1+k := by
        rw [Nat.add_assoc,Nat.add_comm 1 k]
      rw [same]
      exact ih seen

theorem Visits.strict_order (ok : Visits q h s pos out)
    (left : traceAt out.events j = some a) (right : traceAt out.events k = some b)
    (prior : j < k) :
    if q.method.descending then b.index < a.index else a.index < b.index := by
  obtain ⟨_,x⟩ := ok.position left
  obtain ⟨last,y⟩ := ok.position right
  rw [x,y]
  exact q.window.order (Nat.add_lt_add_left prior pos) last

theorem Visits.no_repeat (ok : Visits q h s pos out)
    (left : traceAt out.events j = some a) (right : traceAt out.events k = some b)
    (prior : j < k) : a.index ≠ b.index := by
  obtain ⟨_,x⟩ := ok.position left
  obtain ⟨last,y⟩ := ok.position right
  rw [x,y]
  exact q.window.unique (Nat.add_lt_add_left prior pos) last

theorem prepared_object {ops : Ops S} {r : Request} {i t}
    (obj : r.receiver = .object i) (ok : prepare ops h r = some (.normal q,t)) :
    q.receiver = i ∧ q.length ≤ ArraySearch.limit := by
  rw [prepare,obj] at ok
  dsimp only [ArraySearch.toObject,Option.bind,Outcome.bind] at ok
  obtain ⟨⟨size,next⟩,_,rest⟩ := Assign.bind_some_iff.mp ok
  cases size with
  | normal v =>
    obtain ⟨⟨cast,after⟩,_,ready⟩ := Assign.bind_some_iff.mp rest
    cases cast with
    | normal n =>
      have cap := ArraySearch.length_bounded n
      change ArrayCallback.ready ops r i (ArraySearch.toLength n) after = _ at ready
      unfold ArrayCallback.ready at ready
      split at ready
      · cases alloc : r.method.allocation (ArraySearch.toLength n) with
        | none => rw [alloc] at ready; cases ready; exact ⟨rfl,cap⟩
        | some count =>
          rw [alloc] at ready
          obtain ⟨⟨status,_⟩,_,last⟩ := Assign.map_some ready
          cases status with
          | normal => cases last; exact ⟨rfl,cap⟩
          | _ => cases last
      · cases ready
    | _ => cases ready
  | _ => cases rest

end JsProof.Objects.ArrayCallback
