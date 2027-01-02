import JModelComputedObserve
import JModelPipeline

/-!
Source-selected class shape fixes the frame and its initial object store.
The actual conversions determine both logs and the final counter checked
before the ordered access probes begin.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComputedCoerceFile
open Test262 Test262.ComputedCoerce
open Flow.Linear (Code machine insist)
open ComputedHooks (element sequence_iff)
open AsyncWaitInput (guard_iff)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {caller : Bool} {src : String} {p : ComputedCoerce.Program}

def verify (p : ComputedCoerce.Program) : Code StatePair Unit :=
  .read fun t => insist (checkLogs p.logs t.hooks.extra) <|
    insist (decide (t.hooks.extra.count = p.total)) (.done ())

theorem verify_iff {t : StatePair} : Flow.Runs machine (verify p) t () t ↔
    logsMatch p.logs t.hooks.extra ∧ t.hooks.extra.count = p.total := by
  rw [verify,Flow.Runs.read_iff,guard_iff,guard_iff,checkLogs_iff]
  exact ⟨fun ⟨a,b,_⟩ => ⟨a,of_decide_eq_true b⟩,fun ⟨a,b⟩ => ⟨a,decide_eq_true b,.done⟩⟩

def Evidence (p : ComputedCoerce.Program) :=
  ∃ f h ready final, ComputedOrder.begin p.site = some (f,h) ∧
    Flow.Runs machine (Flow.Series.compile (element (prepare p).1 f) p.entries)
      ⟨(prepare p).2,h⟩ () ready ∧
    Flow.Runs machine (verify p) ready () ready ∧
    Flow.Runs machine (Flow.Series.compile (ComputedObserve.observe f) p.observations)
      ready.object () final

theorem evidence_iff : Evidence p ↔ Effects p := by
  constructor
  · rintro ⟨f,h,t,o,start,updates,checked,reads⟩
    obtain ⟨logs,num⟩ := verify_iff.mp checked
    exact ⟨f,h,t,o,start,sequence_iff.mp updates,logs,num,ComputedObserve.all_iff.mp reads⟩
  · rintro ⟨f,h,t,o,start,updates,logs,num,reads⟩
    exact ⟨f,h,t,o,start,sequence_iff.mpr updates,verify_iff.mpr ⟨logs,num⟩,
      ComputedObserve.all_iff.mpr reads⟩

theorem count_agrees (run : Evidence p) : p.total = count p.entries :=
  (evidence_iff.mp run).counter

theorem file : ComputedCoerce.Pass caller src ↔
    Accepted sys s ComputedCoerce.lex ComputedCoerce.parse caller src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,h,k,done⟩ => ⟨ts,b,h,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,k,done⟩ => ⟨ts,b,h,k,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.ComputedCoerceFile
