import FlowClassArrayBrandProxy

/-! Compilation keeps proxy handles distinct from ordinary names.
    Revocation writes the link table without invoking the handler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IsArrayScripts.BrandFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def freshName (name : String) (k : Code Unit) : Code Unit :=
  .read fun s => insist (ArrayScripts.lookup s.realm name).isNone k

def declare (name : String) (v : V) : Code Unit :=
  .read fun s => .write (bind s name v) (.done ())

def command : Statement → Code Unit
  | .store id arg => freshName id ((input arg).bind (declare id))
  | .capture args => freshName "arg" ((object (captured args)).bind (declare "arg"))
  | .alias => freshName "f" <| fetch signature fun method =>
    let d : Descriptor := .data (.primitive (.number (.ofNat method.length))) false false true
    (object {prototype := some ArrayScripts.functionProto,
             properties := [(Assign.lengthKey,d)]}).bind (declare "f")
  | .setPrototype => prototype
  | .proxy id target handler => freshName id <|
      (installProxy target handler).bind fun p => declare id (.object p)
  | .revocable target handler => .read fun s => insist s.handle.isNone <|
      (installProxy target handler).bind fun p =>
        .read fun t => .write {t with handle := some p} (.done ())
  | .revoke => .read fun s => fetch s.handle fun p => .write (revoke s p) (.done ())
  | .same arg expected => observe arg (.normal expected)
  | .throws arg => observe arg .typeError
  | .arity n => fetch signature fun method => insist (decide (n = method.length)) (.done ())
  | .kind text => .read fun s => fetch (ArrayScripts.lookup s.realm "f") fun
    | .object _ => insist (decide (text = Assignments.ascii "function")) (.done ())
    | _ => .blocked "function alias"

theorem expect {α : Type} [DecidableEq α] (a b : α) (s : State) :
    effect (insist (decide (a = b)) (.done ())) s =
      (if a = b then some s else none).map receipt := by
  by_cases ok : a = b
  · rw [decide_eq_true ok,ite_eq_left ok]
    rfl
  rw [decide_eq_false ok,ite_eq_right ok]
  rfl

theorem command_effect (st s) : effect (command st) s = (step s st).map receipt := by
  cases st with
  | store name arg =>
    rw [command,freshName,effect,step]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (input_effect arg s)
    intros
    rfl
  | capture =>
    rw [command,freshName,effect,step]
    apply allow
    intros
    rfl
  | alias =>
    rw [command,freshName,effect,step]
    apply allow
    intro _
    apply found
    intros
    rfl
  | setPrototype => exact prototype_effect s
  | proxy id target handler =>
    rw [command,freshName,effect,step]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (install_effect target handler s)
    intros
    rfl
  | revocable target handler =>
    rw [command,effect,step]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (install_effect target handler s)
    intros
    rfl
  | revoke =>
    rw [command,effect,step]
    apply found
    intros
    rfl
  | same | throws => exact observe_effect ..
  | arity n =>
    rw [command,step]
    apply found
    intro method
    exact expect n _ _
  | kind text =>
    rw [command,effect,step]
    apply found
    intro v
    cases v with
    | object => exact expect text _ _
    | _ => rfl

end JsProof.Test262.IsArrayScripts.BrandFlow
