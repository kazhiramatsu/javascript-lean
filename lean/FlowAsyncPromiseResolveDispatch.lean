import FlowAsyncPromiseResolveLaunch
import FlowLinearLaunchCheck

/-!
Deliver the concrete method and receiver saved in each queued job.
A late counter write and an abrupt species lookup are distinct from
the ordinary native reaction and assimilation plans.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseResolveComposition
open AsyncPromiseResolve
open PromiseMethod (World Job Pair Call)
open PromiseMethodComposition (Small)
open PromiseNative (returned changed)
open Flow.Linear (Code effect expansion store fetch insist)


def take (i : Inspection) : Action → Small Unit
  | .regular job => PromiseMethodComposition.handle job
  | .listener cap r link => .read fun s =>
    fetch (watchLink i s cap link) (PromiseMethodComposition.reaction cap r)
  | .species dest id => .read fun s =>
    .write (s.log (.dispatch dest (.promise id))) <| .read fun t => .write t.issue <|
      PromiseMethodComposition.invoke (s.pair dest) true (.read "value")
  | .counter dest id => .read fun s =>
    insist (decide (s.read "lateCallCount" = some (PromiseMethod.number 0))) <|
      .write (s.log (.dispatch dest (.promise id))) <| .read fun t => .write t.issue <|
        .read fun u => .write (u.bind "lateCallCount" (.value (PromiseMethod.number 1))) (.done ())

theorem take_eq (i : Inspection) (job : Action) (s : World) :
    store (take i job) s = applyAction i s job := by
  cases job with
  | regular j => exact changed (PromiseMethodComposition.handle_exact s j)
  | listener cap r link =>
    rw [take,Flow.Linear.store_read,Flow.Linear.store_fetch,applyAction]
    cases watchLink i s cap link with
    | none => rfl
    | some l => exact changed (PromiseMethodComposition.reaction_exact s cap r l)
  | species dest id =>
    rw [take,Flow.Linear.store_read,Flow.Linear.store_write,Flow.Linear.store_read,
      Flow.Linear.store_write,changed (PromiseMethodComposition.invoke_exact ..)]
    rfl
  | counter dest id =>
    rw [take,Flow.Linear.store_read,applyAction,lateBody]
    cases decide (s.read "lateCallCount" = some (PromiseMethod.number 0)) <;> rfl

def job (c : Context) (j : Job) := take c.inspect (select c.hooks j)

theorem dispatch_eq (c : Context) (j : Job) (s : World) :
    store (job c j) s = dispatch c s j := take_eq ..

def processor (c : Context) : LinearJobs.Processor World Job where
  fifo := machine c
  handle := job c
  job j s t := by
    rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,dispatch_eq]; rfl

theorem species (c : Context) (s : World) (dest id : Nat)
    (poison : c.hooks.species = some id) {reason : Async.Value}
    (read : s.read "value" = some reason) :
    let t := (s.log (.dispatch dest (.promise id))).issue
    store (job c (PromiseMethod.deferredJob dest (.promise id) .builtin)) s =
      t.attempt (s.pair dest) (.rejected reason) := by
  rw [dispatch_eq]
  exact species_throws c s dest id poison read

theorem retained (c : Context) (s : World) (dest id : Nat)
    (op : Call) (rest : List Call) :
    store (job c (PromiseMethod.deferredJob dest (.promise id) (.custom (op :: rest)))) s =
      store (PromiseMethodComposition.calls (s.pair dest) (some (.promise id)) (op :: rest))
        (s.log (.dispatch dest (.promise id))).issue := by
  rw [dispatch_eq,retained_method,changed (PromiseMethodComposition.calls_exact ..)]

end JsProof.Test262.AsyncPromiseResolveComposition
