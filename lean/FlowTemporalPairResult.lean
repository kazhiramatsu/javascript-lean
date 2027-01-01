import FlowTemporalPairRead

/-!
The returned identity is forced by the actual duration allocation.
Use the final heap length to recover it without guessing an earlier
world. Save it and evaluate the observed fields before checking the
helper comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair
open TemporalBoundary (NewSpan)
open TemporalMatrixComposition (raw)

theorem fresh_length {proto : Family → ObjectId} {payload : Payload}
    (made : w.create proto payload = some (i,t)) : t.heap.nodes.length = i+1 := by
  rw [World.create] at made
  split at made <;> cases made
  change (w.heap.nodes ++ [_]).length = _
  rw [List.length_append]
  rfl

theorem span_iff {unit : Text}
    (call : TemporalDistance.Returns r c s.left s.right s.first s.second w a
      (x.call unit) x.amount t b) :
    (∃ u, NewSpan r.prior x.amount u i t) ↔ t.heap.nodes.length = i+1 := by
  constructor
  · rintro ⟨_,h⟩
    exact fresh_length h.create
  · intro final
    obtain ⟨_,_,_,u,_,id,_,_,_,_,_,_,_,_,_,_,span,_⟩ := call.entered
    have hit : id = i := Nat.succ.inj ((fresh_length span.create).symm.trans final)
    exact ⟨u,hit ▸ span⟩

def result (strict first ym : Bool) (r : Host) (c : Context) (s : Slot) (unit : Text)
    (x : Sample) (e f : Env) (i : ObjectId) : Plan S :=
  TemporalDense.compare
    (seq (raw r c s.left s.right s.first s.second (x.call unit) x.amount)
      (before (fun t _ => t.heap.nodes.length = i+1) (store strict first ym e f x i)))
    x.amount.duration (x.call unit).args

theorem result_iff {unit : Text} :
    Pass (result strict first ym r c s unit x e f i) w a t b ↔
      TemporalDistance.Returns r c s.left s.right s.first s.second w a
        (x.call unit) x.amount t b ∧
      (∃ u, NewSpan r.prior x.amount u i t) ∧
      Locals.write strict first e (key "result") (.object i) = some f ∧
      Locals.Reads strict ym f x i := by
  rw [result,compare_iff,seq_iff]
  constructor
  · rintro ⟨⟨u,l,call,checked⟩,observed⟩
    rw [before_iff,store_iff] at checked
    obtain ⟨id,write,reads,rfl,rfl⟩ := checked
    have hit := TemporalMatrixComposition.invoke_iff.mp
      (compare_iff.mpr ⟨call,observed⟩)
    exact ⟨hit,(span_iff hit).mpr id,write,reads⟩
  · rintro ⟨hit,span,write,reads⟩
    obtain ⟨call,observed⟩ := compare_iff.mp (TemporalMatrixComposition.invoke_iff.mpr hit)
    exact ⟨⟨t,b,call,before_iff.mpr ⟨(span_iff hit).mp span,
      store_iff.mpr ⟨write,reads,rfl,rfl⟩⟩⟩,observed⟩

end JsProof.Test262.TemporalPairComposition
