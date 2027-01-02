import FlowClassStringCompareCatch

/-! Route only a text exception through the catch block. Resolve the
    receiver from the state after borrowing the method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseChecks.CasesFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain Converted conversion_iff invokePlan invoke_iff)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
variable {x y : Text} {i : Nat} {h t : World}
open StringCast (Registry Frame)
open StringCast.CastFlow (conversion models heap loadPlan loadPlan_iff save save_iff ProgramCode)
open Flow.UnicodeSchedule (applyCase)

open Strings.Entrance (Failure)

def resume (p : Handler) (fs : Registry) : Except Failure Text → Code Unit
  | .error (.thrown (.primitive (.text s))) => catchPlan p fs s
  | _ => .blocked "expected a thrown string"

theorem resume_iff {p fs res} :
    Runs machine (resume p fs res) h () t ↔
    res = .error (.thrown (thrownValue p.expected)) ∧ Caught p fs h ∧ t = h := by
  constructor
  · intro ok
    cases res with
    | ok => cases ok
    | error e =>
      cases e with
      | typeError | rangeError => cases ok
      | thrown v =>
        cases v with
        | symbol | object => cases ok
        | primitive d =>
          cases d with
          | text msg =>
            obtain ⟨eq,ok⟩ := catch_iff.mp ok
            rw [eq]
            exact ⟨rfl,ok⟩
          | _ => cases ok
  rintro ⟨rfl,ok⟩
  exact catch_iff.mpr ⟨rfl,ok⟩

def attempt (mode : Bool) (p : Handler) (fs : Registry) : Code Unit :=
  (borrow (target mode p.direction) (.binding p.name)).bind fun _ =>
  .read fun w => fetch (w.extra.read p.name) fun self =>
  (resolve (target mode p.direction) self).bind fun _ =>
  (applyCase (conversion fs) (StringCast.ops fs).strings (domain mode) p.direction self).bind
    (resume p fs)

theorem attempt_iff {mode p fs} :
    Runs machine (attempt mode p fs) h () t ↔
    ∃ w self u, StringMethodLoan.Transferred (target mode p.direction) h (.binding p.name) w ∧
      w.extra.read p.name = some self ∧
      StringMethodLoan.Resolved (target mode p.direction) w self u ∧
      Thrown (StringCast.ops fs).strings u self p.expected t ∧ Caught p fs t := by
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨_,w,assigned,go⟩
    rw [Runs.read_iff] at go
    cases read : w.extra.read p.name with
    | none => rw [read] at go; cases go
    | some self =>
      rw [read,fetch,Runs.bind_iff] at go
      obtain ⟨_,u,met,rest⟩ := go
      obtain ⟨res,z,stop,ok⟩ := Runs.bind_iff.mp rest
      obtain ⟨rfl,caught,rfl⟩ := resume_iff.mp ok
      exact ⟨w,self,u,borrow_iff.mp assigned,read,resolve_iff.mp met,failure_iff.mp stop,caught⟩
  rintro ⟨w,self,u,assigned,read,met,stop,caught⟩
  refine ⟨(),w,borrow_iff.mpr assigned,?_⟩
  rw [Runs.read_iff,read]
  exact .bind (resolve_iff.mpr met) (.bind (failure_iff.mpr stop)
    (resume_iff.mpr ⟨rfl,caught,rfl⟩))

end JsProof.Test262.StringCaseChecks.CasesFlow
