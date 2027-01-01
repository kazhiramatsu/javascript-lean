import FlowDataViewRangeObserve
import Test262DataViewDetach

/-!
Resolve the receiver before the host operation. Detaching updates
only the live-capacity overlay. The plan returns the actual object ID,
so the cut can be related to aliases of that exact backing buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewRangeComposition
open Objects Objects.DataViews Flow.Linear DataViewRange
open DataViewFlow (Trace scriptPlan)
open TypedArrayBrands (V)
variable {h t u : State} {s : Statement} {event : Event} {out : Option Event}
  {xs ys p : DataViewRange.Program} {es : List Event} {strict host : Bool}
  {probe : Probe} {ref : BufferRef} {obj : ObjectId}


def backing (ref : BufferRef) : Code State ObjectId :=
  .read fun h =>
    match ref with
    | .localId name => fetch (h.target name) .done
    | .fromView name => fetch (h.target name) fun id =>
        fetch (DataViewTable.slots h.heap id) fun slot => .done slot.buffer

theorem backing_eq (ref : BufferRef) (h : State) :
    effect (backing ref) h = do
      let id ← h.buffer ref
      return (id,h) := by
  cases ref with
  | localId name =>
    rw [backing,effect,State.buffer]
    dsimp only
    cases h.target name <;> rfl
  | fromView name =>
    rw [backing,effect,State.buffer,State.slot]
    dsimp only
    cases h.target name with
    | none => rfl
    | some id =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind]
      cases DataViewTable.slots h.heap id <;> rfl

def cut (ref : BufferRef) : Code State ObjectId :=
  (backing ref).bind fun id => .read fun current =>
    match current.observe id with
    | .live _ => .write {current with detached := id::current.detached} (.done id)
    | .detached => .blocked "already detached"

theorem cut_eq (ref : BufferRef) (h : State) :
    effect (cut ref) h = do
      let id ← h.buffer ref
      let t ← h.detach id
      return (id,t) := by
  rw [cut,Flow.Linear.sequence,backing_eq]
  cases h.buffer ref with
  | none => rfl
  | some id =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    dsimp only [pure,Option.bind]
    rw [effect,State.detach]
    cases h.observe id <;> rfl

theorem cut_iff :
    Trace (cut ref) h obj t ↔ h.buffer ref = some obj ∧ h.detach obj = some t := by
  rw [Trace,trace_iff,cut_eq]
  constructor
  · intro ran
    obtain ⟨_,found,next⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨_,removed,done⟩ := Assign.bind_some_iff.mp next
    cases done
    exact ⟨found,removed⟩
  · rintro ⟨found,removed⟩
    rw [found]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [removed]
    rfl

theorem preserves (ran : Trace (cut ref) h obj t) : DataViewDetach.Detached h t ref obj :=
  DataViewDetach.successful (cut_iff.mp ran).1 (cut_iff.mp ran).2

theorem no_repeat {other : BufferRef} (ran : Trace (cut ref) h obj t)
    (alias : t.buffer other = some obj) :
    effect (cut other) t = none := by
  rw [cut_eq,alias]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [(preserves ran).noRepeat]

end JsProof.Test262.DataViewRangeComposition
