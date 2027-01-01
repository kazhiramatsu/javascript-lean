import FlowFrameFormula
import FlowLinearAsk
import Test262FrameBody

/-! The callback can read a captured binding, branch, update it, or
return early. A return suppresses every subsequent body instruction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts hiding Flow Runs
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear (ask ask_eq)

def returnValue (f : Frame) : ResultExpr → Code Realm V
  | .empty => .done .undef
  | .fresh kind => .action (fun h => kind.eval h) "result allocation"
  | .value expr => .read fun h => ask (formula f h expr) .done

theorem returnValue_eq (f : Frame) (h : Realm) (r : ResultExpr) :
    effect (returnValue f r) h = r.eval f h := by
  cases r with
  | empty => rfl
  | fresh => exact Flow.Linear.action _ _ _
  | value =>
    rw [returnValue,effect,ask_eq,formula_eq,ResultExpr.eval]
    apply continue_eq; intro; rfl

def save (f : Frame) (name : String) (v : V) : Code Realm (Option V) :=
  .read fun h => fetch (update f h name v) fun t => .write t (.done none)

def increment (f : Frame) (name : String) : Code Realm (Option V) :=
  .read fun h => fetch (f.lookup h name) fun
    | .primitive (.number n) => fetch (CallbackScripts.exactAdd n (.ofNat 1)) fun x =>
      save f name (.primitive (.number x))
    | _ => .blocked "increment operand"

theorem increment_eq (f : Frame) (h : Realm) (name : String) :
    effect (increment f name) h = (do return (none,← FrameScripts.increment f h name)) := by
  rw [increment,effect,FrameScripts.increment]
  cases f.lookup h name with
  | none => rfl
  | some v =>
    cases v with
    | primitive d =>
      cases d with
      | number n =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind]
        cases CallbackScripts.exactAdd n (.ofNat 1) with
        | none => rfl
        | some x =>
          dsimp only [fetch,save,effect,Option.bind_eq_bind,Option.bind]
          cases update f h name (.primitive (.number x)) <;> rfl
      | _ => rfl
    | _ => rfl

def body (f : Frame) : Body → Code Realm (Option V)
  | .skip => .done none
  | .assign name expr => .read fun h => ask (formula f h expr) (save f name)
  | .increment name => increment f name
  | .finish value => (returnValue f value).bind fun v => .done (some v)
  | .branch expr yes no => .read fun h => ask (formula f h expr) fun v =>
      if truth v then body f yes else body f no
  | .seq first tail => (body f first).bind fun
    | none => body f tail
    | some x => .done (some x)

theorem body_eq (f : Frame) (h : Realm) (b : Body) :
    effect (body f b) h = b.eval f h := by
  induction b generalizing h with
  | skip => rfl
  | assign name expr =>
    rw [body,Body.eval,effect,ask_eq,formula_eq]
    apply continue_eq; intro
    rw [save,effect,Flow.Linear.lookup]
    apply continue_eq; intro; rfl
  | increment name => exact increment_eq f h name
  | finish value =>
    rw [body,Body.eval,sequence,returnValue_eq]
    cases value.eval f h with
    | none => rfl
    | some pair => cases pair; rfl
  | branch expr yes no left right =>
    rw [body,Body.eval,effect,ask_eq,formula_eq]
    apply continue_eq; intro v
    cases truth v with
    | true => exact left h
    | false => exact right h
  | seq first tail left right =>
    rw [body,Body.eval,sequence,left]
    apply continue_eq; rintro ⟨v,t⟩
    cases v with
    | none => exact right t
    | some => rfl

theorem body_iff {f : Frame} {h t : Realm} {b : Body} {v : Option V} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (body f b) h)
      (Flow.VM.start (.done v) t) ↔ FrameScripts.Runs f h b v t := by
  rw [Flow.Linear.trace_iff,body_eq,FrameScripts.eval_iff]

end JsProof.Test262.FrameComposition
