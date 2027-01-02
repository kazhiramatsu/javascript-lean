import FlowClassStringCaseDirect
import Test262StringLocaleUnicode

/-! Parameterize the plan by exactly the submitted domain of locale calls.
    Primitive receivers perform an ordinary lookup and do not modify the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLocaleUnicode.LocaleFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (methods models)
open StringLocale (site initial)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open Flow.UnicodeSchedule (applyCase case_effect)
open Strings.LocaleCase (Domain)
variable {permit : Domain}

def receiver (a : Action) : V := .primitive (.text a.subject)

def cast (permit : Domain) (a : Action) :=
  applyCase methods StringCalls.ops permit a.direction (receiver a)

theorem cast_iff {a : Action} {t} (allow : permit a.direction a.subject = true) :
    Runs machine (cast permit a) initial (.ok a.expected) t ↔ a.Valid ∧ t = initial := by
  rw [cast,Flow.Linear.runs_iff,case_effect models,Strings.LocaleCase.normal_iff]
  constructor
  · rintro ⟨_,s,coerced,valid,_,mapping,small⟩
    have hit := Strings.coerce_iff.mpr coerced
    change ((if Strings.allowed a.subject then
      some (Objects.Completion.normal a.subject) else none).map (fun c => (c,initial))) =
        some (.normal s,t) at hit
    split at hit
    · cases hit;exact ⟨⟨StringLocale.listed _,valid,mapping,small⟩,rfl⟩
    cases hit
  rintro ⟨yes,rfl⟩
  refine ⟨rfl,a.subject,.value (Conversion.Exotic.run_iff.mp rfl) ?_,yes.2.1,allow,yes.2.2⟩
  change (if Strings.allowed a.subject then some (Objects.Completion.normal a.subject)
    else none) = _
  exact ite_eq_left (Strings.allowed_iff.mpr yes.2.1)

theorem found (a : Action) :
    Runs machine (resolve (site a.direction) (receiver a)) initial () initial := by
  apply resolve_iff.mpr
  apply StringMethodLoan.resolved
  cases a.direction <;> rfl

def assertion (permit : Domain) (a : Action) : Code Unit :=
  (resolve (site a.direction) (receiver a)).bind fun _ =>
  (cast permit a).bind fun
    | .ok s => expectTrue (decide (s = a.expected))
    | .error _ => .blocked "unexpected casing error"

theorem assertion_iff {a : Action} {t} (allow : permit a.direction a.subject = true) :
    Runs machine (assertion permit a) initial () t ↔ a.Valid ∧ t = initial := by
  rw [assertion,Flow.Linear.joined]
  constructor
  · rintro ⟨_,u,lookup,tail⟩
    rw [Flow.Linear.runs_iff.mp (found a)] at lookup
    cases lookup
    obtain ⟨(_|s),_,run,done⟩ := Runs.bind_iff.mp tail
    · cases done
    obtain ⟨eq,keep⟩ := (Confirms.test ..).run.mp done
    rw [of_decide_eq_true eq] at run
    rw [keep]
    exact (cast_iff allow).mp run
  rintro ⟨valid,rfl⟩
  exact ⟨(),_,Flow.Linear.runs_iff.mp (found a),.bind ((cast_iff allow).mpr ⟨valid,rfl⟩)
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩

end JsProof.Test262.StringLocaleUnicode.LocaleFlow
