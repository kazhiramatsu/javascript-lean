import JModelAtomicRetryIdle
import JModelAtomicRetryWeave

/-!
A completed path has a concrete execution from empty queues. Every
admissible polling transcript passes the source assertions, and every
interleaving of arrivals and readiness records has a byte execution.
The extension property is existential for each finite prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryPair
open Test262 Test262.AtomicRetry
open AsyncAtomicPair (Agent)
open Objects.DataViews (zeros)
open AtomicImmediate (inspected)
open Flow.Linear (machine)
variable {m : Mode} {cs : List AtomicRetry.Command} {first : Agent}
    {checks : List Claim}

def Complete (m : Mode) (cs : List AtomicRetry.Command) (first : Agent) (checks : List Claim) :=
  (m = .shared ∨ first = .b) ∧
  (∃ t, Flow.Runs machine (AtomicRetryQueue.execute m 0 cs) fresh () t ∧
    (∀ k, t.waiting k = []) ∧ t.events = [.wake first.id,.wake first.other.id]) ∧
  (∀ r s, Receive first r → Receive first.other s →
    AtomicRetryClaims.Checked checks (observed m (counts cs)) ((report r ++ report s).map Prod.snd)) ∧
  (∀ little rs actions, Ready m.view 2 0 rs → Weave (arrivals cs) rs actions →
    ∃ t, AtomicRetryWeave.Run (m.span little) actions zeros t ∧ Clear (m.span little) t ∧
      (m.span little).count.read t = 2)

theorem complete_iff : Complete m cs first checks ↔ Drained m cs first checks := by
  constructor
  · rintro ⟨mode,⟨t,run,empty,events⟩,observations,weave⟩
    refine ⟨mode,⟨t,AtomicRetryQueue.execute_iff.mp run,empty,events⟩,
      fun _ _ a b => AtomicRetryCheck.checked_iff.mp (observations _ _ a b),?_⟩
    intro little rs ops ready valid
    obtain ⟨u,mem,clear,total⟩ := weave little rs ops ready valid
    exact ⟨u,AtomicRetryWeave.run_iff.mp mem,clear,total⟩
  · rintro ⟨mode,⟨t,run,empty,events⟩,observations,weave⟩
    refine ⟨mode,⟨t,AtomicRetryQueue.execute_iff.mpr run,empty,events⟩,
      fun _ _ a b => AtomicRetryCheck.checked_iff.mpr (observations _ _ a b),?_⟩
    intro little rs ops ready valid
    obtain ⟨u,mem,clear,total⟩ := weave little rs ops ready valid
    exact ⟨u,AtomicRetryWeave.run_iff.mpr mem,clear,total⟩

def Pair (m : Mode) (checks : List Claim) :=
  (∀ cs first, AtomicRetryPool.Path m .empty cs (.done first) → Complete m cs first checks) ∧
  (∀ cs p, AtomicRetryPool.Path m .empty cs p →
    ∃ tail first, AtomicRetryPool.Path m p tail (.done first)) ∧
  (∀ i, (m.args i).check m.layout = some (m.call i)) ∧
  delay m.delay = some .infinity ∧
  AtomicImmediate.choose (AtomicImmediate.compared m.layout 0)
    (inspected m.layout 0).reply.result .infinity = none

theorem pair_iff : Pair m checks ↔ AtomicRetry.Pair m checks := by
  constructor
  · rintro ⟨complete,extend,args,wait⟩
    refine ⟨fun _ _ h => complete_iff.mp (complete _ _ (AtomicRetryPool.path_iff.mpr h)),
      ?_,args,wait⟩
    intro xs pool h
    obtain ⟨rest,x,ran⟩ := extend xs pool (AtomicRetryPool.path_iff.mpr h)
    exact ⟨rest,x,AtomicRetryPool.path_iff.mp ran⟩
  · rintro ⟨complete,extend,args,wait⟩
    refine ⟨fun _ _ h => complete_iff.mpr (complete _ _ (AtomicRetryPool.path_iff.mp h)),
      ?_,args,wait⟩
    intro xs pool h
    obtain ⟨rest,x,ran⟩ := extend xs pool (AtomicRetryPool.path_iff.mp h)
    exact ⟨rest,x,AtomicRetryPool.path_iff.mpr ran⟩

end JsProof.JSCert.Registered.AtomicRetryPair
