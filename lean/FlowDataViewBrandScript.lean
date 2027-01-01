import FlowDataViewBrandReject

/-!
Rejection is checked in the heap after the argument expression,
including allocations made by that expression. Descriptor extraction
allocates once before the first statement of an accessor program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBrandComposition
open Objects Objects.DataViews Flow.Linear DataViewBrand
open TypedArrayBrands (Atom Store V)
open TypedArrayBrandComposition (atom atom_eq declare declare_eq)
open DataViewFlow (Trace scriptPlan)
variable {h t u : Store} {s : Statement} {es : List V} {out : Option V}
  {target : Target} {xs ys : List Statement} {p : DataViewBrand.Program}
  {strict : Bool} {v : V}


def statements (xs : List Statement) := scriptPlan statement xs

theorem statements_iff :
    Trace (statements xs) h es t ↔ Runs target h xs es t := by
  unfold statements
  constructor
  · induction xs generalizing h es with
    | nil =>
      intro done
      obtain ⟨rfl,rfl⟩ := DataViewFlow.empty.mp done
      exact .nil
    | cons s rest ih =>
      intro whole
      obtain ⟨out,mid,more,one,tail,rfl⟩ := DataViewFlow.next.mp whole
      have combined := Runs.cons (statement_iff.mp one) (ih tail)
      cases out <;> exact combined
  · intro all
    induction all with
    | nil => exact DataViewFlow.empty.mpr ⟨rfl,rfl⟩
    | @cons _ _ out _ _ _ _ head _ ih =>
      apply DataViewFlow.next.mpr
      refine ⟨_,_,_,statement_iff.mpr head,ih,?_⟩
      cases out <;> rfl

theorem append :
    Trace (statements (xs ++ ys)) h es t ↔
      ∃ first mid last, Trace (statements xs) h first mid ∧
        Trace (statements ys) mid last t ∧ es = first ++ last :=
  DataViewFlow.split

def extract : Target → Code Store Unit
  | .method _ => .done ()
  | .getter _ => (DataViewFlow.allocate .plain).bind fun _ => .done ()

theorem extract_eq (target : Target) :
    Flow.Linear.store (extract target) {} = some target.initial := by
  cases target <;> rfl

def program (p : DataViewBrand.Program) : Code Store (List V) :=
  (extract p.target).bind fun _ => statements p.statements

theorem script_iff :
    Trace (program p) {} es t ↔ Runs p.target p.target.initial p.statements es t := by
  rw [← statements_iff,Trace,trace_iff,program,resume,extract_eq]
  exact trace_iff.symm

theorem rejected (ran : Trace (program p) {} es t) (seen : v ∈ es) :
    ∃ u, DataViews.read (DataViewTable.slots u) v = none ∧ Rejected u v p.target := by
  obtain ⟨u,missing,_⟩ := (script_iff.mp ran).rejected seen
  exact ⟨u,missing,untouched missing⟩

end JsProof.Test262.DataViewBrandComposition
