import FlowResizeCallbackRoster
import Test262IteratorResizeCallbackStage

/-! Use the split source and shared handler declaration from the
    staged Test262 certificate. The assembled program must execute the
    ordered borrowed callbacks on the same storage. -/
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
  ∃ pre source outer items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells (Staged.read outer) true items source ∧
    Staged.assemble items = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,h,xs,p,bind,head,spell,parse,ok⟩ =>
    ⟨pre,src,h,xs,p,bind,head,spell,parse,checked_iff.mp ok⟩,
    fun ⟨pre,src,h,xs,p,bind,head,spell,parse,ok⟩ =>
    ⟨pre,src,h,xs,p,bind,head,spell,parse,checked_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (Staged.passBoth cert bind comment strict)

end JsProof.Test262.IteratorResizeCallbackComposition
