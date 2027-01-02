import FlowTypedSetBigIntStep

/-! One ledger for all commands and a sufficiently large bound for
every transfer in the series. The power call is tested for every
numeric approximation, without a fixed result for Math.pow. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigIntComposition
open TypedSetBigInt
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSetPrimitive (State)
open TypedSetStore (Edits image Concrete Representative)
open TypedSetStoreComposition (buildBoth both_iff assertResult assert_iff)
open TypedSetGateComposition (Linked)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (expect expect_iff)
open TypedSequencePlans (Eventually)
open Flow.Linear (Code effect fetch require isolate)
open GeneratorMeta (V)
open Values (Number)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {n fuel : Nat} {old next last : Edits}
  {x y : Number} {cmd : Command} {ans : Answer} {z u : End State}
  {cs ds : List Command} {p : TypedSetBigInt.Program}

def Chain (e : Element) (n : Nat) (f : Factory) (x : Number) (fuel : Nat)
    (cs : List Command) (old last : Edits) :=
  Trace (Flow.Series.compile (move e n f x fuel) cs) old () last

theorem append : Chain e n f x fuel (cs ++ ds) old last ↔
    ∃ next, Chain e n f x fuel cs old next ∧ Chain e n f x fuel ds next last :=
  Flow.Series.trace_append

theorem cons : Chain e n f x fuel (cmd::cs) old last ↔
    ∃ next, Trace (move e n f x fuel cmd) old () next ∧ Chain e n f x fuel cs next last := by
  rw [Chain,Trace,Flow.VM.execution_iff,Flow.Series.cons]
  exact ⟨fun ⟨mid,a,b⟩ => ⟨mid,Flow.VM.execution_iff.mpr a,Flow.VM.execution_iff.mpr b⟩,
    fun ⟨mid,a,b⟩ => ⟨mid,Flow.VM.execution_iff.mp a,Flow.VM.execution_iff.mp b⟩⟩

theorem compiled (method : Methods e n f) (ok : Sequence e n f old cs) (x : Number) :
    ∃ last, Eventually (fun fuel => Chain e n f x fuel cs old last) := by
  induction ok with
  | done => exact ⟨_,0,fun _ _ => .refl⟩
  | step run bytes _ ih =>
    obtain ⟨z,first⟩ := run x
    obtain ⟨i,head⟩ := continue_call method first bytes
    obtain ⟨last,j,tail⟩ := ih
    refine ⟨last,max i j,fun k enough => ?_⟩
    exact cons.mpr ⟨_,head k (Nat.le_trans (Nat.le_max_left _ _) enough),
      tail k (Nat.le_trans (Nat.le_max_right _ _) enough)⟩

theorem restored (method : Methods e n f)
    (all : ∀ x, ∃ fuel last, Chain e n f x fuel cs old last) :
    Sequence e n f old cs := by
  induction cs generalizing old with
  | nil => exact .done
  | cons cmd cs ih =>
    obtain ⟨_,_,first⟩ := all (.ofNat 0)
    obtain ⟨mid,head,_⟩ := cons.mp first
    obtain ⟨⟨_,baseline⟩,bytes⟩ := single method head
    have every (x) : (∃ z, Completed e n old cmd mid x z) ∧
        ∃ fuel last, Chain e n f x fuel cs mid last := by
      obtain ⟨fuel,last,ran⟩ := all x
      obtain ⟨_,one,rest⟩ := cons.mp ran
      obtain ⟨⟨z,step⟩,_⟩ := single method one
      cases common baseline step
      exact ⟨⟨z,step⟩,fuel,last,rest⟩
    exact .step (fun x => (every x).1) bytes (ih fun x => (every x).2)

theorem chain_iff (method : Methods e n f) :
    (∀ x, ∃ last, Eventually (fun fuel => Chain e n f x fuel cs old last)) ↔
      Sequence e n f old cs := by
  constructor
  · intro run
    apply restored method
    intro x
    obtain ⟨last,fuel,ok⟩ := run x
    exact ⟨fuel,last,ok fuel (Nat.le_refl _)⟩
  · exact fun ok => compiled method ok

end JsProof.Test262.TypedSetBigIntComposition
