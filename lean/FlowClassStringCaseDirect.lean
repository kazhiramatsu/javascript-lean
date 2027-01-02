import FlowClassStringCaseCall

/-! Literal receivers consult String.prototype with the actual
    primitive as this. Neither the lookup nor casing may modify this
    pristine realm, so separate source sections can be concatenated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCase.CaseFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (methods models)
open StringCaseLegacy (site initial)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open Flow.UnicodeSchedule (applyCase allPoints case_iff)

def receiver (a : Action) : V := .primitive (.text a.subject)

def cast (a : Action) := applyCase methods StringCalls.ops allPoints a.direction (receiver a)

theorem cast_iff {a t} :
    Runs machine (cast a) initial (.ok a.expected) t ↔ a.Valid ∧ t = initial := by
  rw [cast,case_iff models]
  constructor
  · rintro ⟨_,s,coerced,valid,mapping,small⟩
    have hit := Strings.coerce_iff.mpr coerced
    change ((if Strings.allowed a.subject then
      some (Objects.Completion.normal a.subject) else none).map (fun c => (c,initial))) =
        some (.normal s,t) at hit
    split at hit
    · cases hit; exact ⟨⟨StringGuard.listed _,valid,mapping,small⟩,rfl⟩
    cases hit
  rintro ⟨yes,rfl⟩
  exact Strings.Casing.normal_iff.mp (yes.runs StringCalls.ops initial)

theorem found (a : Action) :
    Runs machine (resolve (site a.direction) (receiver a)) initial () initial := by
  apply resolve_iff.mpr
  apply StringMethodLoan.resolved
  cases a.direction <;> rfl

def assertion (a : Action) : Code Unit :=
  (resolve (site a.direction) (receiver a)).bind fun _ =>
  (cast a).bind fun
    | .ok s => expectTrue (decide (s = a.expected))
    | .error _ => .blocked "unexpected casing error"

theorem assertion_iff {a t} : Runs machine (assertion a) initial () t ↔ a.Valid ∧ t = initial := by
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
    exact cast_iff.mp run
  rintro ⟨valid,rfl⟩
  exact ⟨(),_,Flow.Linear.runs_iff.mp (found a),.bind (cast_iff.mpr ⟨valid,rfl⟩)
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩

end JsProof.Test262.StringCase.CaseFlow
