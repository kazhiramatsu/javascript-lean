import FlowResizeIterationBatch

/-! Source preservation for the direct typed-array iterator case list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedRABIteratorComposition
open TypedRABIterator
open ResizeIteration (Batch batch_iff Item Typed typed_item)
variable {p : TypedRABIterator.Program} {xs : List IteratorResize.Case}

theorem runs_iff : Batch Typed xs ↔ TypedRABIterator.Runs xs := by
  rw [batch_iff,← TypedRABIterator.loops,Values.checked_all]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    (exists_congr fun _ => typed_item).trans TypedRABIterator.case_iff.symm

def Checked (p : TypedRABIterator.Program) := p.cases ≠ [] ∧ Batch Typed p.cases

theorem checked_iff : Checked p ↔ Passed p := and_congr Iff.rfl runs_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABIterator.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABIterator.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedRABIteratorComposition
