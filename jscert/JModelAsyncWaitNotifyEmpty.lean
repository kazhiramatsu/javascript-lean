import JModelAsyncWaitVacant

/-!
After validating the fixed Int32 view and index, run all probes.
The authenticated NaN helper contributes nine repetitions. The
boundary profile consumes its explicit list instead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitNotifyEmpty
open Test262 Test262.AtomicNotify
open AsyncWaitVacant (loop loop_iff checks)
open Flow.Linear (machine)
variable {S W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict nan : Bool} {src : String}
  {p : AtomicNotify.Program} {s : AtomicNotify.State S} {caller key n : Nat}

def Evidence (caller key : Nat) (s : AtomicNotify.State S) (nan : Bool)
    (p : AtomicNotify.Program) :=
  p.nan = nan ∧ p.entries.isEmpty = false ∧
  Flow.Runs machine AsyncWaitCount.checked () (.ok ⟨input.fixed.record,0,0⟩) () ∧
  ∃ t, Flow.Runs machine (loop caller key p.entries) s () t

theorem result_iff (free : s.waiting key = []) :
    p.nan = nan ∧ AtomicNotify.Runs strict p n ↔
    Evidence caller key s nan p ∧ n = p.entries.length := by
  constructor
  · rintro ⟨tag,used,tested,count⟩
    obtain ⟨t,run,_⟩ := series tested caller key s free
    exact ⟨⟨tag,used,AsyncWaitCount.location,t,loop_iff.mpr run⟩,count⟩
  · rintro ⟨⟨tag,used,_,t,run⟩,count⟩
    exact ⟨tag,used,checks run,count⟩

theorem file (caller key : Nat) (s : AtomicNotify.State S) (free : s.waiting key = []) :
    AtomicNotify.PassAs nan strict src ↔ Accepted sys w AtomicNotify.lex
      AtomicNotify.parse strict src (Evidence caller key s nan) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,n,lex,parsed,h⟩
    exact ⟨ts,p,lex,parsed,((result_iff free).mp h).1⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    exact ⟨ts,p,_,lex,parsed,(result_iff free).mpr ⟨h,rfl⟩⟩

end JsProof.JSCert.Registered.AsyncWaitNotifyEmpty
