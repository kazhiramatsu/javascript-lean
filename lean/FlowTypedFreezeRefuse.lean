import FlowTypedViewSequence
import FlowClassIntegrityRun
import Test262TypedFreeze

/-! An extensibility refusal short-circuits freezing. The conclusion
requires no behavior from ownKeys, descriptor reads or writes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFreezeComposition
open TypedFreeze TypedViewPlan TypedViewComposition
open IteratorResize (Region Buffer)
open Objects.Resizable (Block)
open Objects.TypedArrays (Witness Element)
open Flow.Linear (Code machine require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {l : Layout} {b c : Block} {s : Buffer}
  {x : Slot} {r : Region} {p : TypedFreeze.Program} {xs : List TypedFreeze.Op}
open Flow.Integrity (operate operate_iff methods models)
open Objects.TypedArrays.IntegrityPrefix (denied)
open TypedCtorNewComposition (executeAt executeAt_iff)
open Objects (Heap ObjectId)

theorem refuses_first {S Q R : Type} {sys : Flow.System (Heap S) Q R}
    {m : Flow.Integrity.Methods S Q R} {id : ObjectId} {h t : Heap S}
    (no : Runs sys (m.prevent id) h (.normal false) t) :
    Runs sys (operate m (.object id) (.set .frozen)) h .typeError t := by
  rw [operate,Flow.Integrity.run,Flow.Integrity.start,Flow.ObjectEffect.next,
    Flow.ObjectEffect.next]
  exact Runs.bind_iff.mpr ⟨.normal false,t,Runs.bind_iff.mpr ⟨_,_,no,.done⟩,.done⟩

def freeze (w : Witness) (id : ObjectId) : Code Unit Unit :=
  let m := methods (Objects.TypedArrays.IntegrityPrefix.methods w)
  executeAt (operate m (.object id) (.set .frozen)) heap .typeError heap

theorem freeze_iff {w : Witness} {id : ObjectId} :
    Trace (freeze w id) () () () ↔
      Objects.Integrity.apply (Objects.TypedArrays.IntegrityPrefix.methods w)
        heap (.object id) (.set .frozen) = some (.typeError,heap) := by
  rw [freeze,executeAt_iff]
  exact Flow.Effect.Implements.trace
    (operate_iff (models machine _) (.object id) (.set .frozen))

theorem frozen (w : Witness) : Trace (freeze w w.id) () () () := by
  rw [freeze,executeAt_iff,Trace,Flow.VM.execution_iff]
  exact refuses_first (((models machine _).prevent w.id).mpr (denied heap w))

def refuse (l : Layout) (e : Element) (x : Slot) (expected : Bool) : Code State Unit :=
  Flow.Linear.insist expected <| Flow.Linear.fetch (locate l x) fun r =>
    .read fun z =>
      let w := witness x r e z.2
      require (w.length = r.length z.1.size) <| verify (freeze w x.index)

theorem refuse_iff {expected : Bool} {u : State} :
    Trace (refuse l e x expected) (s,b) () u ↔
      expected = true ∧ (s,b) = u ∧ ∃ r,
        locate l x = some r ∧ (witness x r e b).length = r.length s.size ∧
        Objects.Integrity.apply (Objects.TypedArrays.IntegrityPrefix.methods (witness x r e b))
          heap (.object x.index) (.set .frozen) = some (.typeError,heap) := by
  rw [refuse,Trace,Flow.VM.execution_iff]
  cases expected with
  | false => exact ⟨fun err => (by cases err),fun err => (nomatch err.1)⟩
  | true =>
    cases found : locate l x with
    | none =>
      constructor
      · intro err; cases err
      · rintro ⟨_,_,_,bad,_⟩; cases bad
    | some r =>
      dsimp only [Flow.Linear.insist,ite_true,Flow.Linear.fetch]
      rw [ite_eq_left rfl,Runs.read_iff,require_iff,← Flow.VM.execution_iff]
      constructor
      · rintro ⟨size,ran⟩
        obtain ⟨done,eq⟩ := verify_iff.mp ran
        exact ⟨rfl,eq,r,rfl,size,freeze_iff.mp done⟩
      · rintro ⟨_,eq,_,same,size,done⟩
        cases same
        exact ⟨size,verify_iff.mpr ⟨freeze_iff.mpr done,eq⟩⟩

end JsProof.Test262.TypedFreezeComposition
