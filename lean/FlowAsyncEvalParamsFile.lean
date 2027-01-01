import FlowAsyncEvalParamsRun
import Test262AsyncEvalParams

/-! Whole-source comparison for immediate and promise clients. The
initial value of the global slot is universally quantified. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEvalParamsComposition
open Flow.Linear (Code effect fetch)
open AsyncEvalParams (Global Store Attempt Route Observation)

def Pass (promise strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith AsyncEvalParams.lexAll strict effective ts ∧
    AsyncEvalParams.parse promise ts = some p ∧ ∀ old, Success p old

theorem check_iff {required : AsyncEvalParams.Modes} {p : Source} :
    AsyncEvalParams.check required p = true ↔ required = .sloppy ∧ ∀ old, Success p old := by
  rw [AsyncEvalParams.check_iff]
  exact and_congr Iff.rfl (forall_congr' fun _ => success_iff.symm)

theorem pass_iff {promise strict : Bool} {effective : String} :
    Pass promise strict effective ↔ AsyncEvalParams.Pass promise strict effective := by
  constructor
  · rintro ⟨mode,ts,p,lexed,parsed,all⟩
    exact ⟨mode,ts,p,lexed,parsed,fun old => success_iff.mp (all old)⟩
  · rintro ⟨mode,ts,p,lexed,parsed,all⟩
    exact ⟨mode,ts,p,lexed,parsed,fun old => success_iff.mpr (all old)⟩

theorem pass {header body source : String} {ts : AsyncEvalParams.Tokens} {p : Source}
    {required : AsyncEvalParams.Modes} {promise : Bool}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncEvalParams.lexAll body = .ok ts)
    (parsed : AsyncEvalParams.parse promise ts = some p)
    (ok : AsyncEvalParams.check required p = true)
    (strict : Bool) (included : required.includes strict = true) :
    Pass promise strict (script strict source) :=
  pass_iff.mpr (AsyncEvalParams.pass bind comment tokens parsed ok strict included)

theorem Pass.delivery {promise strict : Bool} {effective : String}
    (ok : Pass promise strict effective) :
    strict = false ∧ ∃ ts p, LexedWith AsyncEvalParams.lexAll strict effective ts ∧
      AsyncEvalParams.parse promise ts = some p ∧
      ∀ old, ∃ c h s jobs t, Trace p old c h s jobs t ∧ h.global = old ∧ h.locals = [] ∧
        jobs.length = (if promise then 2 else 0) ∧
        t.tasks.unhandled = [] ∧ t.data.signals = (if promise then [Async.undef] else []) := by
  obtain ⟨mode,ts,p,lexed,parsed,all⟩ := ok
  obtain ⟨channel,_⟩ := (AsyncEvalParams.fits_iff p promise).mp (AsyncEvalParams.recognized parsed)
  refine ⟨mode,ts,p,lexed,parsed,?_⟩
  intro old
  obtain ⟨c,h,s,jobs,t,tr⟩ := all old
  obtain ⟨_,_,preserved,none,_,count,delivery⟩ := tr.effects
  refine ⟨c,h,s,jobs,t,tr,preserved,none,?_,delivery.handled,?_⟩
  · rw [count,← channel]
    cases p.client <;> rfl
  · rw [delivery.signals,← channel]
    rfl

end JsProof.Test262.AsyncEvalParamsComposition
