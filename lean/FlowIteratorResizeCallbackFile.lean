import FlowResizeCallbackRoster

/-! Bind the ordered borrowed callback schedule to the same
lexer, parser and effective source as the conformance judgment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorResizeCallbackComposition
open IteratorResizeCallback
open ResizeClosure (Complete complete_iff ordinaryProgram OrdinaryVisit ordinary_item)
variable {p : IteratorResizeCallback.Program} {xs : List IteratorResizeCallback.Case}

theorem runs_iff : Complete IteratorResizeCallback.initial ordinaryProgram OrdinaryVisit xs ↔ IteratorResizeCallback.Runs xs := by
  rw [complete_iff,← IteratorResizeCallback.loops,Values.checked_all]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    ordinary_item.trans IteratorResizeCallback.case_iff.symm

def Checked (p : IteratorResizeCallback.Program) :=
  p.cases ≠ [] ∧ Complete IteratorResizeCallback.initial ordinaryProgram OrdinaryVisit p.cases

theorem checked_iff : Checked p ↔ Passed p := and_congr Iff.rfl runs_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorResizeCallback.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (IteratorResizeCallback.passBoth bind comment lex read checked mode)

end JsProof.Test262.IteratorResizeCallbackComposition
