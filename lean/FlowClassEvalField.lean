import FlowClassEvalDispatch
import Test262ClassEvalField

/-!
An initializer is either run now or stored for one later invocation.
The latter may create an additional lexical function and immediately
call it. Construction may also force the slot before the public driver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FieldFlow
open Values Objects FieldEval
open Flow (Plan Runs)

variable {s : Setup} {p : Payload} {site : Point}

def initializer (p : Payload) : Step p FieldEval.Slot :=
  match p.position with
  | .field => mapped (eval .field) .stored
  | _ => .read fun
    | true => .blocked "new instance marker already written"
    | false => .done (.normal .deferred false)

def deferred (p : Payload) (site : Point) : Step p Product :=
  match p.position with
  | .field => .blocked "immediate field cannot be deferred"
  | .thunk | .nested true => eval site
  | .nested false => mapped (eval site) discard
  | .bindAndCall => next (eval site) fun fn => mapped (invoke fn) discard

def force (p : Payload) (cell : FieldEval.Slot) (site : Point) : Step p Product :=
  match cell with
  | .deferred => deferred p site
  | .stored v => invoke v

def finish (c : Class) (cell : FieldEval.Slot) : Step c.init FieldEval.Slot :=
  match c.gate with
  | .constructor => mapped (force c.init cell .constructor) (fun _ => cell)
  | _ => pure cell

def construct (c : Class) : Step c.init FieldEval.Slot :=
  next (initializer c.init) (finish c)

theorem initializer_iff :
    Realizes (machine s p) (initializer p) (fresh (initField s p)) := by
  intro b r t
  dsimp only [initializer,initField]
  cases p.position with
  | field =>
    rw [realizes_map eval_iff FieldEval.Slot.stored]
    cases b <;> rfl
  | _ =>
    rw [Runs.read_iff]
    cases b with
    | false => exact done_iff
    | true => exact blocked

theorem deferred_iff :
    Realizes (machine s p) (deferred p site) (later s p site) := by
  intro b r t
  rw [deferred,later]
  cases p.position with
  | field =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩
      obtain ⟨_,_,rest⟩ := splitBind bad
      obtain ⟨_,_,absurd⟩ := splitBind rest
      cases absurd
  | thunk =>
    rw [eval_iff]
    cases b <;> cases FieldEval.perform s p site <;> rfl
  | nested returns =>
    cases returns with
    | true =>
      rw [eval_iff]
      cases b <;> cases FieldEval.perform s p site <;> rfl
    | false =>
      rw [realizes_map eval_iff discard]
      cases b <;> rfl
  | bindAndCall =>
    dsimp only
    rw [realizes_next (g := fun fn flag => do
        let out ← Product.call fn s p flag
        return out.map discard) eval_iff (fun fn => realizes_map (invoke_iff fn) discard)]
    cases b <;> rfl

theorem force_iff (cell : FieldEval.Slot) :
    Realizes (machine s p) (force p cell site) (cell.invoke s p site) := by
  cases cell with
  | deferred => exact deferred_iff
  | stored v => exact invoke_iff v

theorem finish_iff (c : Class) (cell : FieldEval.Slot) :
    Realizes (machine s c.init) (finish c cell) (finishConstruction s c cell) := by
  intro b r t
  rw [finish,finishConstruction]
  cases c.gate with
  | constructor => exact realizes_map (force_iff cell) (fun _ => cell)
  | _ => exact realizes_pure cell

theorem construct_iff (c : Class) :
    Realizes (machine s c.init) (construct c) (fresh (FieldEval.construct s c)) := by
  intro b r t
  rw [construct,realizes_next initializer_iff (finish_iff c)]
  cases b <;> rfl

end JsProof.Test262.Classes.FieldFlow
