import FlowClassEvalField
import Test262ClassEval

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FieldFlow
open Values Objects FieldEval
open Flow (Plan Runs)

variable {s : Setup}

def throughMethod (c : Class) (slot : FieldEval.Slot) : Step c.init (Option Datum) :=
  if !c.hidden then mapped (force c.init slot .publicCall) Product.datum
  else match c.gate with
    | .method false true => pure slot.datum
    | .method false false => .blocked "class member does not return a value"
    | .method true returns =>
      mapped (force c.init slot .method) fun x => if returns then x.datum else some .undef
    | _ => reject

def inspect (c : Class) (slot : FieldEval.Slot) : Selection → Step c.init (Option Datum)
  | .object => pure none
  | .read =>
    if !c.hidden then pure slot.datum
    else match c.gate with
      | .method .. => pure none
      | _ => pure (some .undef)
  | .call => throughMethod c slot

theorem public_iff (c : Class) (cell : FieldEval.Slot) :
    Realizes (machine s c.init) (throughMethod c cell) (FieldEval.publicCall s c cell) := by
  intro b r t
  rw [throughMethod,FieldEval.publicCall]
  by_cases visible : (!c.hidden) = true
  · rw [ite_eq_left visible,ite_eq_left visible]
    exact realizes_map (force_iff cell) Product.datum
  · rw [ite_eq_right visible,ite_eq_right visible]
    cases c.gate with
    | method runs returns =>
      cases runs with
      | false =>
        cases returns with
        | true => exact realizes_pure cell.datum
        | false => exact blocked
      | true =>
        exact realizes_map (force_iff cell) (fun x => if returns then x.datum else some .undef)
    | _ => exact realizes_reject

theorem inspect_iff (c : Class) (slot : FieldEval.Slot) (sel : Selection) :
    Realizes (machine s c.init) (inspect c slot sel) (fun b => FieldEval.inspect s c slot b sel) := by
  cases sel with
  | object => exact realizes_pure none
  | call => exact public_iff _ _
  | read =>
    intro b r t
    dsimp only [inspect,FieldEval.inspect]
    by_cases visible : (!c.hidden) = true
    · rw [ite_eq_left visible,ite_eq_left visible]
      exact realizes_pure slot.datum
    · rw [ite_eq_right visible,ite_eq_right visible]
      cases c.gate <;> exact realizes_pure _

theorem accepts_iff {p : Payload} {out : Trace p} {goal : Goal} :
    Goal.accepts out goal = true ↔ Satisfied out goal := by
  refine ⟨satisfied,?_⟩
  intro passed
  cases passed with
  | effect eq =>
    rename_i _ written
    rw [Goal.accepts,eq]
    cases written <;> rfl
  | «syntax» hit _ _ expected =>
    rw [Goal.accepts]
    have same := (agrees_iff ..).mpr expected
    cases last : out.last with
    | syntaxError =>
      rw [last] at same
      exact same
    | _ => rw [last] at hit; cases hit
  | observe eq expected =>
    rw [Goal.accepts,eq]
    exact (Bool.and_eq_true ..).mpr ⟨(agrees_iff ..).mpr expected,(Harness.same_iff ..).mpr rfl⟩

end JsProof.Test262.Classes.FieldFlow
