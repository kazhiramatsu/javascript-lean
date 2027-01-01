import FlowClassUnboundConstructor

/-! A missing this binding prevents every effect of the key expression.
    The alternative order uses the very same constructor program. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperUnbound.UnboundFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout noCalls no_calls)
open DeleteRedirect (derived start reference normal operations errorId Constructed)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)
open Flow.OrdinarySuper (resolve resolve_iff)
open Flow.ObjectEffect (next chain)

def current : Code Answer :=
  .read fun h =>
  match ObjectBox.lookup h Delete.thisName with
  | some v => .done (.normal v)
  | none => (emit CompoundEnv.referenceError).bind fun e => .done (.throwValue e)

theorem current_iff : Implements machine current Delete.current := by
  intro h v t
  rw [Flow.Linear.runs_iff,current,effect,Delete.current]
  cases ObjectBox.lookup h Delete.thisName <;> rfl

def construct (msg : Text) :=
  Flow.Constructor.invoke (operations msg) (.done (.ok ())) (create msg) derived.ctor

theorem construct_effect (msg h) :
    effect (construct msg) h = some (SuperCall.run (operations msg) derived.ctor h) :=
  Flow.Constructor.invoke_effect (ops := operations msg) (args := .done (.ok ()))
    (fun _ => rfl) (create_effect msg) _ _

def computed (msg : Text) : Code Answer :=
  (construct msg).bind fun
    | .stopped _ (some e) | .initializer _ (some e) => .done (.throwValue e)
    | .normal id => .done (.normal (.object id))
    | _ => .blocked "base construction unavailable"

theorem computed_iff (msg) : Implements machine (computed msg) (index msg) := by
  intro h v t
  rw [Flow.Linear.runs_iff,computed,sequence,construct_effect,index]
  cases SuperCall.run (operations msg) derived.ctor h with
  | mk status u =>
    cases status with
    | normal => rfl
    | stopped _ err | initializer _ err => cases err <;> rfl

abbrev Left := Code (Objects.Completion SuperRef.Pending)

def receiverFirst (msg : Text) : Left := resolve derived.prototype current (computed msg)

def keyFirst (msg : Text) : Left :=
  next (computed msg) fun raw => resolve derived.prototype current (.done (.normal raw))

theorem receiver_iff (msg) : Implements machine (receiverFirst msg) (standard msg) :=
  resolve_iff _ current_iff (computed_iff msg)

theorem key_iff (msg) : Implements machine (keyFirst msg) (changed msg) :=
  chain (computed_iff msg) fun _ => resolve_iff _ current_iff (Implements.done _)

theorem skipped (k : Code Answer) {h : World} (empty : ObjectBox.lookup h Delete.thisName = none)
    (id : ObjectId) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (resolve id current k) h)
      (Flow.VM.start (.done (.throwValue (CompoundEnv.referenceError h).1))
        (CompoundEnv.referenceError h).2) := by
  rw [Flow.Linear.trace_iff,resolve,next,sequence,effect_of_implements current_iff,
    Delete.uninitialized empty]
  rfl

end JsProof.Test262.SuperUnbound.UnboundFlow
