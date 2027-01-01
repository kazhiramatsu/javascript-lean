import FlowClassCallEntry
import FlowClassErrorUnbound
import Test262SuperCallsFailure

/-! Make failure sites and their initial state explicit. The second
    super call starts with the successful first invocation's heap.
    Errors in the argument expression and in the constructor body
    use the exact thrown object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperCalls.CallFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open SuperErrors (Expected)
open SuperMethod.MethodFlow (Code noCalls no_calls layout make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open SuperErrors.ErrorFlow (errorObject error_effect caught caught_effect finish finish_effect)

def tries : Failure → Code Entry
  | .argument =>
    (errorObject SuperErrors.testCtor).bind fun err =>
    generate.bind fun fn =>
    (layout (some Delete.objectLayout)).bind fun child =>
    .read fun t =>
      .done {heap := t, thrown := some err, plan := {
        child, parent := Delete.objectLayout.ctor, target := child.ctor,
        args := .thrower fn err, body := .empty }}
  | .construction =>
    (errorObject SuperErrors.testCtor).bind fun err =>
    (derivedEntry (.given []) (.raise err)).bind fun e => .done {e with thrown := some err}
  | .invalid =>
    (make (ObjectBox.functionObject 2)).bind fun parse =>
    save "evaluatedArg" (flag false) <|
    (layout (some Delete.objectLayout)).bind fun child =>
    (Flow.ObjectEffect.lift fun h =>
      Objects.Prototypes.objectSet Objects.Proxies.inert h
        (.object child.ctor) (.object parse)).bind fun
      | .normal _ =>
        .read fun t => .done {heap := t, plan := {
          child, parent := Delete.objectLayout.ctor, target := child.ctor,
          args := .mark, body := .empty, parse := some parse }}
      | _ => .blocked "failed to install invalid superclass"
  | .duplicate => derivedEntry (.given []) .empty

theorem tries_effect (f : Failure) :
    effect (tries f) SuperErrors.initial = f.tries.map (fun e => (e,e.heap)) := by
  cases f
  · rw [tries,Failure.tries,sequence,error_effect]
    cases SuperErrors.fresh SuperErrors.initial SuperErrors.testCtor with
    | none => rfl
    | some pair => cases pair; rfl
  · rw [tries,Failure.tries,sequence,error_effect]
    cases SuperErrors.fresh SuperErrors.initial SuperErrors.testCtor with
    | none => rfl
    | some pair => cases pair; rfl
  · rfl
  · rfl

def start (e : Entry) : Failure → Code Unit
  | .duplicate => (call e.plan).bind fun _ => .done ()
  | _ => .done ()

theorem start_effect (e f) :
    effect (start e f) e.heap = (f.start e).map fun t => ((),t) := by
  cases f <;> try rfl
  rw [start,sequence,call_effect,Failure.start]
  cases e.run with
  | none => rfl
  | some r => cases r; rfl

def handle : Why → Code V
  | .reference => emit CompoundEnv.referenceError
  | .type => caught .typeError
  | .raised err => .done err
  | .unsupported => .blocked "unsupported exception"

theorem handle_effect (why h) : effect (handle why) h = Why.caught h why := by
  cases why <;> try rfl
  exact caught_effect .typeError h

def leave (f : Failure) : Code Unit :=
  finish.bind fun status =>
    match f,status with
    | .duplicate,.normal (.object _) => .done ()
    | .duplicate,_ => .blocked "missing old this"
    | _,.throwValue outer =>
      .read fun w => insist (CompoundEnv.referenceMatch w outer) (.done ())
    | _,_ => .blocked "fall-through did not throw"

theorem leave_effect (f h) :
    effect (leave f) h = (Failure.endBody h f).map fun t => ((),t) := by
  rw [leave,sequence,finish_effect]
  cases f <;> rw [Failure.endBody] <;>
    cases SuperErrors.finishDerived h with
    | none => rfl
    | some r =>
      rcases r with ⟨status,t⟩
      cases status with
      | normal v => cases v <;> rfl
      | typeError => rfl
      | throwValue err =>
        first
        | rfl
        | dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [effect]
          cases CompoundEnv.referenceMatch t err <;> rfl

end JsProof.Test262.SuperCalls.CallFlow
