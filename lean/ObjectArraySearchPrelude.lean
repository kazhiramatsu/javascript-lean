import ObjectArraySearch

/-!
Extraction of the effects of a successful preparation. A zero
captured length skips the optional conversion altogether. Otherwise
fromIndex is converted in the heap left by length conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySearch
open Values

variable {S : Type}
inductive Started (ops : Ops S) (r : Request) (i : ObjectId) (h : Heap S) :
    Nat → Query S → Heap S → Prop where
  | empty : Started ops r i h 0 (requestQuery ops r i 0 none) h
  | omitted : r.fromIndex = none →
      Started ops r i h (n+1) (requestQuery ops r i (n+1) none) h
  | converted : r.fromIndex = some input →
      ops.convert h input = some (.normal k,t) →
      Started ops r i h (n+1) (requestQuery ops r i (n+1) (some k)) t

def Measured (ops : Ops S) (h : Heap S) (r : Request) (q : Query S) (t : Heap S) :=
  ∃ i u raw v length a, toObject ops h r.receiver = some (.normal i,u) ∧
    ops.get u i Assign.lengthKey = some (.normal raw,v) ∧
    ops.convert v raw = some (.normal length,a) ∧ Started ops r i a (toLength length) q t

variable {ops : Ops S} {h t : Heap S} {r : Request} {q : Query S} {i n : Nat}

theorem started_iff :
    afterLength ops r i n h = some (.normal q,t) ↔ Started ops r i h n q t := by
  constructor
  · intro ok
    cases n with
    | zero => cases ok; exact .empty
    | succ n =>
      unfold afterLength at ok
      cases offset : r.fromIndex with
      | none => rw [offset] at ok;cases ok;exact .omitted offset
      | some input =>
        rw [offset] at ok
        obtain ⟨⟨status,_⟩,step,last⟩ := Assign.map_some ok
        cases status with
        | normal => cases last; exact .converted offset step
        | _ => cases last
  · intro proof
    cases proof with
    | empty => rfl
    | omitted offset => unfold afterLength;rw [offset]
    | converted offset ran =>
      unfold afterLength;rw [offset]
      dsimp only
      rw [ran];rfl

theorem measured_iff : prepare ops h r = some (.normal q,t) ↔ Measured ops h r q t := by
  constructor
  · intro ok
    obtain ⟨⟨boxed,_⟩,box,rest⟩ := Assign.bind_some_iff.mp ok
    cases boxed with
    | normal =>
      obtain ⟨⟨raw,_⟩,read,rest⟩ := Assign.bind_some_iff.mp rest
      cases raw with
      | normal =>
        obtain ⟨⟨length,_⟩,conv,last⟩ := Assign.bind_some_iff.mp rest
        cases length with
        | normal => exact ⟨_,_,_,_,_,_,box,read,conv,started_iff.mp last⟩
        | _ => cases last
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨_,_,_,_,_,_,box,read,conv,start⟩
    rw [captured box read conv]
    exact started_iff.mpr start

theorem measured_length (ok : Measured ops h r q t) :
    ∃ i u raw v length a, toObject ops h r.receiver = some (.normal i,u) ∧
      ops.get u i Assign.lengthKey = some (.normal raw,v) ∧
      ops.convert v raw = some (.normal length,a) ∧
      q.window.length = toLength length ∧ q.receiver = i := by
  obtain ⟨_,_,_,_,_,_,box,read,conv,start⟩ := ok
  refine ⟨_,_,_,_,_,_,box,read,conv,?_⟩
  generalize toLength _ = n at *
  cases start <;> exact ⟨window_length ..,rfl⟩

end JsProof.Objects.ArraySearch
