import JModelAtomicRetryProgress
import JModelPipeline

/-!
Read the workers from the accepted script and retain the scheduled
notification semantics for all finite prefixes and completed paths.
The no-waiter case and the two-agent case have separate observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryFile
open Test262 Test262.AtomicRetry
open AtomicRetryIdle (Capable capable_iff)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : AtomicRetry.Program} {n : Nat}

def Behavior (p : AtomicRetry.Program) : Prop :=
  match p.client with
  | .idle => AtomicRetryIdle.Idle p.checks
  | .pair m => AtomicRetryPair.Pair m p.checks

theorem behavior_iff : Behavior p ↔ AtomicRetry.Behavior p := by
  unfold Behavior AtomicRetry.Behavior
  cases p.client with
  | idle => exact AtomicRetryIdle.idle_iff
  | pair _ => exact AtomicRetryPair.pair_iff

def Evidence (p : AtomicRetry.Program) (n : Nat) :=
  p.checks = prescribed p.client ∧ Capable p.client.view.layout.big ∧
    Behavior p ∧ n = totalChecks p.client

theorem evidence_iff : Evidence p n ↔ AtomicRetry.Runs strict p n :=
  ⟨fun ⟨all,probe,run,count⟩ => ⟨all,capable_iff.mp probe,behavior_iff.mp run,count⟩,
    fun ok => ⟨ok.complete,capable_iff.mpr ok.capable,behavior_iff.mpr ok.safe,ok.checked⟩⟩

theorem file : AtomicRetry.Pass strict src ↔
    Accepted sys s AtomicRetry.lex AtomicRetry.parse strict src (fun p => ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,done⟩ => ⟨ts,b,h,r,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,k,done⟩ => ⟨ts,b,k,h,r,evidence_iff.mp done⟩⟩

theorem workers
    (run : Accepted sys s AtomicRetry.lex AtomicRetry.parse strict src (fun p => ∃ n, Evidence p n)) :
    ∃ ts p n codes, LexedWith AtomicRetry.lex strict src ts ∧ AtomicRetry.parse ts = some p ∧
      Spawned ts p codes ∧ Evidence p n ∧
      (p.client = .idle → AtomicRetryIdle.Idle p.checks) ∧
      ∀ m, p.client = .pair m → ∀ cs first, AtomicRetryPool.Path m .empty cs (.done first) →
        AtomicRetryPair.Complete m cs first p.checks ∧
        (arrivals cs).Perm [first,first.other] ∧
        (m = .shared → arrivals cs = order cs) ∧
        (∀ v, m = .split v → order cs = [.b,.a]) := by
  obtain ⟨ts,b,read,parsed,k,done⟩ := accepted_iff.mp run
  obtain ⟨codes,spawned⟩ := consumed parsed
  have behavior := done.2.2.1
  unfold Behavior at behavior
  refine ⟨ts,b,k,codes,read,parsed,spawned,done,?_,?_⟩
  · intro solo
    rw [solo] at behavior
    exact behavior
  · intro mode pair cs first path
    rw [pair] at behavior
    exact ⟨behavior.1 _ _ path,fifo (AtomicRetryPool.path_iff.mp path)⟩

end JsProof.JSCert.Registered.AtomicRetryFile
