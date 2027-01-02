import FlowClassStringCompareRoute
import FlowLinearIsolate

/-! Initialize the result and object, then commit the installed binding
    before the borrowed call. A failed receiver conversion determines
    the exception independently of every possible locale engine. -/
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

def freshResult (mode : Bool) (p : Handler) : Frame :=
  ({heap := start mode} : Frame).write p.result .undef

def protect (mode : Bool) (p : Handler) : Code Unit :=
  (Flow.Linear.isolate (freshResult mode p) (loadPlan (.object p.fields))).bind fun pair =>
  .write (pair.2.write p.name pair.1).heap (attempt mode p pair.2.methods)

def Protected (mode : Bool) (p : Handler) (z : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (protect mode p) (start mode))
    (Flow.VM.start (.done ()) z)

theorem protect_iff {mode p z} :
    Protected mode p z ↔
    ∃ v x t self u, StringCast.Initialized (freshResult mode p) (.object p.fields) v x ∧
      StringMethodLoan.Transferred (target mode p.direction) (x.write p.name v).heap
        (.binding p.name) t ∧ t.extra.read p.name = some self ∧
      StringMethodLoan.Resolved (target mode p.direction) t self u ∧
      Thrown (StringCast.ops x.methods).strings u self p.expected z ∧ Caught p x.methods z := by
  rw [Protected,Flow.VM.execution_iff,protect,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,x⟩,_,loaded,ran⟩
    rw [Runs.write_iff] at ran
    obtain ⟨t,self,u,rest⟩ := attempt_iff.mp ran
    exact ⟨v,x,t,self,u,loadPlan_iff.mp (Flow.Linear.isolate_iff.mp loaded).1,rest⟩
  rintro ⟨v,x,t,self,u,init,rest⟩
  exact ⟨(v,x),_,Flow.Linear.isolate_iff.mpr ⟨loadPlan_iff.mpr init,rfl⟩,
    .write (attempt_iff.mpr ⟨t,self,u,rest⟩)⟩

theorem plain_handler {p z} : Protected false p z ↔ p.Passed z := protect_iff

def handler (p : StringLocaleFields.Handler) : Handler :=
  ⟨p.name,p.fields,p.direction,p.result,p.binder,p.expected⟩

theorem locale_handler {p : StringLocaleFields.Handler} {z} :
    Protected true (handler p) z ↔ p.Passed z := by
  rw [protect_iff]
  constructor
  · rintro ⟨v,x,t,self,u,init,saved,read,resolved,thrown,rest⟩
    refine ⟨v,x,t,self,u,init,saved,read,resolved,thrown,?_,rest⟩
    have stopped := Strings.Entrance.stopped_iff.mpr
      (Strings.Entrance.Ran.thrown (arg:=none) thrown.1 thrown.2)
    exact fun _ => stopped _ _
  rintro ⟨v,x,t,self,u,init,saved,read,resolved,thrown,_,rest⟩
  exact ⟨v,x,t,self,u,init,saved,read,resolved,thrown,rest⟩

end JsProof.Test262.StringCaseChecks.CasesFlow
