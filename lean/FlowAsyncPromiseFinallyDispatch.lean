import FlowAsyncPromiseFinallyObserve
import FlowAsyncPromiseMethodReaction
import FlowLinearLaunchCheck

/-!
The cleanup handler has zero arguments. Its return is resolved with
the selected constructor. The recovery route saves the original
completion and the subsequent assimilation dispatch can run later.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseFinallyComposition
open AsyncPromiseFinally
open PromiseMethod (World Job Pair)
open Async (Outcome)
open Flow.Linear (effect store expansion fetch insist)


def adopt (cap : Pair) : Application → Code Unit
  | .entered child => attempt cap (.fulfilled (.promise child.dest))
  | .denied e => attempt cap (.rejected e)

theorem adopt_eq (cap : Pair) (app : Application) (s : State) :
    store (adopt cap app) s = adopted s cap app := by
  cases app <;> exact attempt_eq ..

def clean (f : File) (cap : Pair) (r : Outcome) : Code Unit :=
  (handler cap r 0).bind fun _ =>
    (coerce f.family f.cleanupResult).bind fun source =>
      (wrap f source (.recover r)).bind (adopt cap)

theorem clean_eq (f : File) (cap : Pair) (r : Outcome) (s : State) :
    store (clean f cap r) s = cleanup f s cap r := by
  rw [clean,Flow.Linear.store_then,handler_eq,cleanup]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.store_bind,coerce_eq]
  cases promiseResolve (s.handler cap r 0) f.family f.cleanupResult with
  | none => rfl
  | some a =>
    obtain ⟨id,t⟩ := a
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_bind,wrap_eq]
    cases register f t id (.recover r) with
    | none => rfl
    | some u => exact adopt_eq cap u.1 u.2

def respond (cap : Pair) (r : Outcome) : Code Unit :=
  if r.isRejection then attempt cap r else
    (handler cap r 1).bind fun _ =>
      (beginWith .native .returned Async.unitResult).bind fun id =>
        attempt cap (.fulfilled (.promise id))

theorem respond_eq (cap : Pair) (r : Outcome) (s : State) :
    store (respond cap r) s = returned s cap r := by
  rw [respond,returned]
  cases r.isRejection with
  | true => exact attempt_eq cap r s
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide),Flow.Linear.store_then,handler_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_bind,beginWith_eq]
    cases immediate (s.handler cap r 1) .native .returned Async.unitResult with
    | none => rfl
    | some a => exact attempt_eq cap _ a.2

def assimilating (f : File) (dest id : Nat) : Code Unit :=
  .read fun s => .write (s.replace (s.world.log (.dispatch dest (.promise id)))) <|
    .read fun t => .write (t.replace t.world.issue) <|
      (wrap f id (.forward (s.world.pair dest))).bind fun
      | .entered _ => .done ()
      | .denied e => attempt (s.world.pair dest) (.rejected e)

theorem assimilating_eq (f : File) (dest id : Nat) (s : State) :
    store (assimilating f dest id) s = assimilate f s dest id := by
  rw [assimilating,Flow.Linear.store_read,Flow.Linear.store_write,Flow.Linear.store_read,
    Flow.Linear.store_write,Flow.Linear.store_bind,wrap_eq,assimilate]
  let t := s.replace (s.world.log (.dispatch dest (.promise id))).issue
  change (register f t id (.forward (s.world.pair dest)) >>= _) =
    (register f t id (.forward (s.world.pair dest)) >>= _)
  cases register f t id (.forward (s.world.pair dest)) with
  | none => rfl
  | some a =>
    obtain ⟨app,u⟩ := a
    cases app with
    | entered => rfl
    | denied e => exact attempt_eq _ _ u

def native (j : Job) := world.lift id (PromiseMethodComposition.handle j)

theorem native_eq (j : Job) (s : State) : store (native j) s = s.native j := by
  rw [native,Flow.Linear.lift_store,PromiseNative.changed (PromiseMethodComposition.handle_exact ..),
    State.native]
  change (PromiseMethod.handle s.world j).map _ = _
  cases PromiseMethod.handle s.world j <;> rfl

def passOn (f : File) (cap child : Pair) (r : Outcome) : Code Unit :=
  if f.forwarded (.forward cap) == 1 && r.isRejection then attempt child r
  else native (.forward cap child,r)

theorem passOn_eq (f : File) (cap child : Pair) (r : Outcome) (s : State) :
    store (passOn f cap child r) s = forward f s cap child r := by
  rw [passOn,forward]
  cases (f.forwarded (.forward cap) == 1 && r.isRejection) with
  | true => exact attempt_eq _ _ _
  | false => exact native_eq _ _

def apply (f : File) : AsyncPromiseFinally.Task → Code Unit
  | .cleanup cap r => clean f cap r
  | .returned cap r => respond cap r
  | .observer cap r => notify f cap r
  | .assimilate dest id => assimilating f dest id
  | .forward cap child r => passOn f cap child r
  | .native j => native j

theorem apply_eq_task (f : File) (op : AsyncPromiseFinally.Task) (s : State) :
    store (apply f op) s = dispatch f s op := by
  cases op with
  | cleanup => exact clean_eq ..
  | returned => exact respond_eq ..
  | observer => exact notify_eq ..
  | assimilate => exact assimilating_eq ..
  | forward => exact passOn_eq ..
  | native => exact native_eq ..

def job (f : File) (j : Job) : Code Unit := fetch (decode j) (apply f)

theorem job_eq (f : File) (j : Job) (s : State) : store (job f j) s = handle f s j := by
  rw [job,Flow.Linear.store_fetch,handle]
  cases decode j with
  | none => rfl
  | some op => exact apply_eq_task f op s

def processor (f : File) (_ : Unit) : LinearJobs.Processor State Job where
  fifo := f.engine
  handle := job f
  job j s t := by rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,job_eq]; rfl

end JsProof.Test262.AsyncPromiseFinallyComposition
