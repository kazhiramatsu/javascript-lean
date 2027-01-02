import JModelArraySetterLoop

/-! Statements outside the observed call retain the unmodified callback
read port. Do not silently insert setter dispatch into those programs. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open Test262.CallbackScripts (Frame Table Part Operand)
open Objects.ArrayCallback (Invocation boolean truth)
variable {f : Frame} {fs : Table} {c : CallbackScripts.Call}

open SearchEffects.HookFlow (input input_effect term term_effect update update_effect)
open SearchEffects (bindName project)
open Flow.Linear.Gate (allow found)

def plain (fs : Table) := call (ordinary fs) (CallbackScripts.ops fs)

theorem plain_effect (fs c h) : effect (plain fs c) h = CallbackScripts.Call.eval fs h c :=
  call_effect (ordinary_ok fs) c h

def expr (fs : Table) : CallbackScripts.Expr → Code V
  | .input x => input x
  | .call c => (plain fs c).bind fun
    | .normal v => .done v
    | _ => .blocked "uncaught callback expression"
  | .hasOwn base key => (term base).bind fun
    | .object id => .read fun t =>
        fetch (t.node id) fun o => fetch (key.eval (project t)) fun k =>
          .done (boolean (o.own k).isSome)
    | _ => .blocked "invalid property receiver"

theorem expr_effect (fs e h) : effect (expr fs e) h = CallbackScripts.Expr.eval fs h e := by
  cases e with
  | input x => exact input_effect x h
  | call c =>
    rw [expr,CallbackScripts.Expr.eval]
    apply receiving (plain_effect fs c h)
    intro out t
    cases out <;> rfl
  | hasOwn a key =>
    rw [expr,CallbackScripts.Expr.eval]
    apply receiving (term_effect a h)
    intro x t
    cases x with
    | object i =>
      rw [effect]
      apply Reads.visit
      intro o
      apply Reads.visit
      intro k
      rfl
    | _ => rfl

def localStep (fs : Table) : CallbackScripts.Statement → Code Unit
  | .declaration .. => .done ()
  | .bind fresh name e => .read fun h =>
      insist (fresh || (SearchEffects.lookup h name).isSome) <|
        (expr fs e).bind fun v => .read fun t => .write (bindName t name v) (.done ())
  | .uninitialized name => .read fun h =>
      if (SearchEffects.lookup h name).isSome then .done ()
      else .write (bindName h name .undef) (.done ())
  | .write a key e => (term a).bind fun
    | .object i => .read fun t => fetch (key.eval (project t)) fun k =>
        (expr fs e).bind (update i k)
    | _ => .blocked "invalid write target"
  | .define p => SearchEffects.HookFlow.install p
  | .setPrototype name => SearchEffects.HookFlow.prototype name
  | .setMethod a k p => SearchEffects.HookFlow.method a k p
  | .skip c => (plain fs c).bind fun
    | .normal _ => .done ()
    | _ => .blocked "uncaught callback statement"
  | .same neg a b => (expr fs a).bind fun x =>
      (expr fs b).bind fun y => insist (ArrayScripts.same neg x y) (.done ())
  | .truth e => (expr fs e).bind fun
    | .primitive (.flag true) => .done ()
    | _ => .blocked "expected true"
  | .throws reason c => (plain fs c).bind fun out =>
      .read fun t => insist (SearchEffects.matchesError t reason out) (.done ())

theorem local_effect (fs s h) :
    effect (localStep fs s) h = (CallbackScripts.step fs h s).map receipt := by
  cases s with
  | declaration => rfl
  | bind fresh name e =>
    rw [localStep,effect,CallbackScripts.step]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expr_effect fs e h)
    intros
    rfl
  | uninitialized name =>
    rw [localStep,effect,CallbackScripts.step]
    cases (SearchEffects.lookup h name).isSome <;> rfl
  | write a key e =>
    rw [localStep,CallbackScripts.step]
    apply Flow.Linear.Gate.value (term_effect a h)
    intro x t
    cases x with
    | object i =>
      rw [effect]
      apply found
      intro k
      apply Flow.Linear.Gate.value (expr_effect fs e t)
      exact update_effect i k
    | _ => rfl
  | define p => exact SearchEffects.HookFlow.install_effect p h
  | setPrototype n => exact SearchEffects.HookFlow.prototype_effect n h
  | setMethod a k p => exact SearchEffects.HookFlow.method_effect a k p h
  | skip c =>
    rw [localStep,CallbackScripts.step]
    apply Flow.Linear.Gate.value (plain_effect fs c h)
    intro out t
    cases out <;> rfl
  | same neg a b =>
    rw [localStep,CallbackScripts.step]
    apply Flow.Linear.Gate.value (expr_effect fs a h)
    intro x t
    apply Flow.Linear.Gate.value (expr_effect fs b t)
    intro y u
    dsimp only
    cases ArrayScripts.same neg x y <;> rfl
  | truth e =>
    rw [localStep,CallbackScripts.step]
    apply Flow.Linear.Gate.value (expr_effect fs e h)
    intro x t
    cases x with
    | primitive d =>
      cases d with
      | flag b => cases b <;> rfl
      | _ => rfl
    | _ => rfl
  | throws reason c =>
    rw [localStep,CallbackScripts.step]
    apply Flow.Linear.Gate.value (plain_effect fs c h)
    intro out t
    rw [effect]
    dsimp only
    cases SearchEffects.matchesError t reason out <;> rfl

end JsProof.JSCert.Registered.ArraySetterVM
