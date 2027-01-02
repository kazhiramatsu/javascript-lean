import FlowTypedViewLengthTrace

/-! The policy-free run exactly matches the execution relation with
a supplied schedule. Every run that passed the stronger safety guards
can drop those guards without changing any final component. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLengthComposition
open TypedViewLength
open TypedArrayStates (Layout targetId bufferId)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block resized Resize)
open TypedArrayResize (Size)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {p : TypedViewLength.Program} {l : Layout} {b t : Block}
  {x v : Option Nat} {ss tail : List Step} {bits rest : List Bool} {allow tight : Bool}
  {call : Objects.Calls Unit} {f : Field} {a y z : Option TypedViewLength.Formula} {req : Size} {n : Nat}
variable {u : State}

theorem projects (ran : Run l tight call ss (b,x,bits) (t,v,[])) :
    Execution l b x ss bits t v := by
  induction ss generalizing b x bits with
  | nil => cases empty.mp ran; exact .done
  | cons cmd ss ih =>
    cases cmd with
    | declare => exact .declare (ih (declare.mp ran))
    | expect =>
      obtain ⟨⟨_,eq,_,get⟩,rest⟩ := expect.mp ran
      exact .expect eq get (ih rest)
    | attempt =>
      cases bits with
      | nil =>
        obtain ⟨_,first,_⟩ := cons.mp ran
        exact False.elim (exhausted first)
      | cons =>
        obtain ⟨_,_,idx,_,moved,rest⟩ := resize.mp ran
        exact .attempt idx moved (ih rest)

theorem execution_iff : Run l false call ss (b,x,bits) (t,v,[]) ↔
    Execution l b x ss bits t v := by
  refine ⟨projects,fun ran => ?_⟩
  induction ran with
  | done => exact empty.mpr rfl
  | declare _ ih => exact declare.mpr ih
  | expect eq get _ ih =>
    exact expect.mpr ⟨⟨_,eq,(fun h => nomatch h),get⟩,ih⟩
  | attempt idx changed _ ih =>
    exact resize.mpr ⟨_,_,idx,(fun h => nomatch h),changed,ih⟩

theorem erase (ran : Run l true call ss (b,x,bits) (t,v,[]))
    (next : Objects.Calls Unit) : Run l false next ss (b,x,bits) (t,v,[]) :=
  execution_iff.mpr (projects ran)

theorem schedule_length (ran : Run l tight call ss (b,x,bits) (t,v,[])) :
    bits.length = attempts ss := by
  have exec := projects ran
  clear ran
  induction exec with
  | done => rfl
  | declare _ ih => exact ih
  | expect _ _ _ ih => exact ih
  | attempt _ _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.TypedViewLengthComposition
