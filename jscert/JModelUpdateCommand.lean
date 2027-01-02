import JModelUpdateSubject

/-!
An initializer can mutate the object store before the target binding
is written. The observation reads the computed value and keeps every
write it caused, including a postfix increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Postfix
open Test262 Test262.Update
open GeneratorMeta (V)
open ObjectBox (World State)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
open Objects.Update (Operation)

variable {Q R : Type} {sys : System World Q R}
  {h t : World} {v : V}

def initial : Update.Init → Code Q R V
  | .evaluate e => observe e
  | other => .action (fun h => initializeValue h other) "unsupported update initializer"

theorem initialized {arg : Update.Init} : Runs sys (initial arg) h v t ↔ Initializer h arg v t := by
  cases arg with
  | evaluate e =>
    rw [initial,viewed]
    constructor
    · exact Initializer.evaluate
    · intro ok
      cases ok with
      | evaluate value => exact value
  | _ => rw [initial,Runs.action_iff,init_iff] <;> intro _ bad <;> cases bad

def store (lhs : Target) (v : V) : Code Q R Unit :=
  (see fun h => target h lhs).bind fun r =>
    normal (Flow.ObjectEffect.lift (fun h => save h r v)) fun _ => .done ()

def command : Command → Code Q R Unit
  | .declare _ => .done ()
  | .initialize x arg =>
    (Flow.ObjectEffect.inspect fun h => (ObjectBox.lookup h x).isSome).bind fun _ =>
      (initial arg).bind fun v => .read fun u => .write (ObjectBox.put u x v) (.done ())
  | .assign lhs value => store lhs value
  | .run op lhs => normal (change op lhs) fun _ => .done ()
  | .check mode e exp =>
    (observe e).bind fun v => (see fun _ => exp.result).bind fun want =>
      Flow.ObjectEffect.require (mode.test v want)

theorem step {c : Command} : Runs sys (command c) h () t ↔ Step h c t := by
  constructor
  · intro ok
    cases c with
    | declare x =>
      cases ok
      exact .declare
    | «initialize» x arg =>
      obtain ⟨_,_,bound,rest⟩ := Runs.bind_iff.mp ok
      obtain ⟨has,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp bound
      obtain ⟨v,u,value,save⟩ := Runs.bind_iff.mp rest
      rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at save
      obtain ⟨_,rfl⟩ := save
      exact .initialize has (initialized.mp value)
    | assign lhs value =>
      obtain ⟨_,_,ref,rest⟩ := Runs.bind_iff.mp ok
      obtain ⟨located,rfl⟩ := seen.mp ref
      obtain ⟨⟨⟩,_,saved,last⟩ := normal_iff.mp rest
      cases last
      exact .assign located (Flow.ObjectEffect.atomic _ |>.mp saved)
    | run op lhs =>
      obtain ⟨_,_,inc,last⟩ := normal_iff.mp ok
      cases last
      exact .run (changed.mp inc)
    | check mode e exp =>
      obtain ⟨_,_,effect,rest⟩ := Runs.bind_iff.mp ok
      obtain ⟨_,_,expected,test⟩ := Runs.bind_iff.mp rest
      obtain ⟨want,rfl⟩ := seen.mp expected
      obtain ⟨passed,rfl⟩ := Flow.ObjectEffect.require_iff.mp test
      exact .check (viewed.mp effect) want passed
  · intro ok
    cases ok with
    | declare => exact .done
    | «initialize» has value =>
      exact Runs.bind_iff.mpr ⟨(),_,Flow.ObjectEffect.inspect_iff.mpr ⟨has,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,initialized.mpr value,.read (.write .done)⟩⟩
    | assign ref saved =>
      exact Runs.bind_iff.mpr ⟨_,_,seen.mpr ⟨ref,rfl⟩,normal_iff.mpr
        ⟨(),_,Runs.action_iff.mpr saved,.done⟩⟩
    | run inc => exact normal_iff.mpr ⟨_,_,changed.mpr inc,.done⟩
    | check value want passed =>
      exact Runs.bind_iff.mpr ⟨_,_,viewed.mpr value,Runs.bind_iff.mpr
        ⟨_,_,seen.mpr ⟨want,rfl⟩,Flow.ObjectEffect.require_iff.mpr ⟨passed,rfl⟩⟩⟩

end JsProof.JSCert.Registered.Postfix
