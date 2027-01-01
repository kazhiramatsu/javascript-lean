import FlowPromiseBarrierInvoke
import FlowSeries

/-!
A reference is resolved against the current frame before the call.
Only commands with an explicit result assertion check for undefined.
Saving an element retains the original index across later iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBarrierComposition
open PromiseBarrier
open Flow.Linear (effect machine expansion fetch insist store store_then store_bind store_iff)

def result (check : Bool) (r : Reply) : Code Unit :=
  if check then
    .read fun w => insist (decide (r = .undef)) <|
      .write {w with assertions := w.assertions + 1} (.done ())
  else .done ()

def command (f : File) : Command → Code Unit
  | .observe q => verify f.method none [q]
  | .increment second =>
    .read fun w =>
      .write (if second then {w with second := w.second + 1}
        else {w with first := w.first + 1}) (.done ())
  | .save k reject =>
    .read fun w => fetch (w.get f.method (.current reject)) fun fn =>
      .write {w with saved := (k,fn)::w.saved} (.done ())
  | .call target v check =>
    .read fun w => fetch (w.get f.method target) fun fn =>
      (invoke f fn v).bind (result check)

theorem command_eq (f : File) (x : Command) (w : World) :
    store (command f x) w = w.step f x := by
  cases x with
  | observe q => exact verify_eq f.method none [q] w
  | increment second => cases second <;> rfl
  | save k reject =>
    rw [command,Flow.Linear.store_read,World.step]
    cases w.get f.method (.current reject) <;> rfl
  | call target v check =>
    rw [command,Flow.Linear.store_read,World.step]
    cases w.get f.method target with
    | none => rfl
    | some fn =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind]
      rw [store_bind,invoke_eq]
      cases w.invoke f fn v with
      | none => rfl
      | some p =>
        obtain ⟨_,reply⟩ := p
        cases check <;> cases reply <;> rfl

def block (f : File) := Flow.Series.compile (command f)

theorem block_eq (f : File) (xs : List Command) (w : World) :
    store (block f xs) w = commands f xs w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    change store ((command f x).bind fun _ => block f xs) w = _
    rw [store_then,command_eq,commands]
    cases w.step f x with
    | none => rfl
    | some next => exact ih next

theorem block_iff {f : File} {xs : List Command} {w t : World} :
    Flow.Runs machine (block f xs) w () t ↔ PromiseBarrier.Runs f w xs t := by
  rw [store_iff,block_eq,commands_iff]

theorem block_append {f : File} {xs ys : List Command} {w t : World} :
    Flow.VM.Trace expansion (Flow.VM.start (block f (xs ++ ys)) w)
        (Flow.VM.start (.done ()) t) ↔
      ∃ u, Flow.VM.Trace expansion (Flow.VM.start (block f xs) w) (Flow.VM.start (.done ()) u) ∧
        Flow.VM.Trace expansion (Flow.VM.start (block f ys) u) (Flow.VM.start (.done ()) t) :=
  Flow.Series.trace_append

end JsProof.Test262.PromiseBarrierComposition
