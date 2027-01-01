import FlowFrameEntry
import Test262FrameInputs

/-! Instantiate declarations in source order. Expression operands
thread the same heap. Capturing arguments allocates after evaluating
the supplied items, and a literal closure is registered at its use. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts hiding Flow Runs
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear (ask ask_eq)

def declare (fs : Table) : List Statement → Code Realm Table
  | [] => .done fs
  | .declaration name code :: ss => .read fun h =>
    insist (FrameScripts.lookup h name).isNone <|
      let (fn,next) := register h code
      .write (bindName next name (.object fn.id)) (declare ((name,fn)::fs) ss)
  | .constructor :: ss => .read fun h =>
    insist (FrameScripts.lookup h "foo").isNone <|
      .write (emptyConstructor h) (declare fs ss)
  | _ :: ss => declare fs ss

theorem declare_eq (fs : Table) (h : Realm) (ss : List Statement) :
    effect (declare fs ss) h = instantiate fs h ss := by
  induction ss generalizing fs h with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | declaration | constructor =>
      rw [declare,effect,Flow.Linear.test,instantiate]
      apply continue_eq; intro
      exact ih _ _
    | _ => exact ih _ _

def resolve (fs : Table) : Target → Code Realm Closure
  | .named id =>
    fetch (fs.find? (fun pair => pair.1 == id)) fun (_,fn) =>
      .read fun h => fetch (FrameScripts.lookup h id) fun
      | .object i => insist (i == fn.id) (.done fn)
      | _ => .blocked "callback is not an object"
  | .literal fn => .read fun h =>
    let (closure,next) := register h fn
    .write next (.done closure)

theorem resolve_eq (fs : Table) (h : Realm) (x : Target) :
    effect (resolve fs x) h = x.eval fs h := by
  cases x with
  | literal => rfl
  | named =>
    rw [resolve,Target.eval]
    apply lookup_eq; rintro ⟨name,fn⟩
    rw [effect]
    apply lookup_eq; intro v
    cases v with
    | object =>
      dsimp only
      rw [Flow.Linear.test]; rfl
    | _ => rfl

def input : FrameScripts.Input → Code Realm V
  | .plain value => .action (fun h => lifted h (value.eval (project h))) "array input"
  | .fresh a => .action (fun h => a.eval h) "input allocation"
  | .capture items => .read fun h =>
    fetch (lifted h (SearchScripts.evalList SearchScripts.Term.eval (project h) items))
      fun (vs,t) =>
        let (i,next) := arguments t vs
        .write next (.done (.object i))
  | .prototype => .read fun h => fetch (constructorPrototype h) fun i => .done (.object i)
  | .evaluator => .done (.object evalId)
  | .global => .done (.object FrameScripts.global)
  | .read name prop =>
    .read fun h => fetch (FrameScripts.lookup h name) fun
    | .object i => fetch (prop.eval (project h)) fun k => fetch (FrameScripts.read h i k) .done
    | _ => .blocked "expected property base"
  | .field k value => .read fun h => fetch (lifted h (value.eval (project h))) fun (v,t) =>
    let (x,u) := allocate t (SearchScripts.plain.put k (.fresh v))
    .write u (.done x)

theorem input_eq (h : Realm) (x : FrameScripts.Input) :
    effect (input x) h = x.eval h := by
  cases x with
  | plain | fresh => exact Flow.Linear.action _ _ _
  | capture | field =>
    rw [input,effect,FrameScripts.Input.eval]
    apply lookup_eq; rintro ⟨v,t⟩; rfl
  | prototype =>
    rw [input,effect,FrameScripts.Input.eval]
    apply lookup_eq; intro; rfl
  | evaluator | global => rfl
  | read =>
    rw [input,effect,FrameScripts.Input.eval]
    apply lookup_eq; intro v
    cases v with
    | object =>
      apply lookup_eq; intro
      apply lookup_eq; intro; rfl
    | _ => rfl

def operands : List FrameScripts.Input → Code Realm (List V)
  | [] => .done []
  | head::tail =>
    (input head).bind fun v => (operands tail).bind fun vs => .done (v :: vs)

theorem operands_eq (h : Realm) (xs : List FrameScripts.Input) :
    effect (operands xs) h = inputs h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [operands,sequence,input_eq,inputs]
    apply continue_eq; rintro ⟨v,t⟩
    rw [sequence,ih]
    apply continue_eq; rintro ⟨vs,u⟩; rfl

end JsProof.Test262.FrameComposition
