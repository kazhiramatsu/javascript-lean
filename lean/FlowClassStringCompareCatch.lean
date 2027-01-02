import FlowClassStringCompareBody

/-! A failed conversion does not call the casing algorithm. Bind the
    exception in a temporary scope, then resume in the heap left
    after conversion. A throw skips assignment to the result. -/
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

theorem failure_iff {mode fs d v msg} :
    Runs machine (applyCase (conversion fs) (StringCast.ops fs).strings (domain mode) d v)
      h (.error (.thrown (.primitive (.text msg)))) t ↔
    Thrown (StringCast.ops fs).strings h v msg t := by
  rw [Flow.UnicodeSchedule.failed_iff (models _),Strings.Entrance.stopped_iff]
  constructor
  · intro failure
    cases failure with
    | thrown nonnull cast => exact ⟨nonnull,cast⟩
    | receiver _ _ arg => cases arg
  exact fun ⟨nonnull,cast⟩ => .thrown nonnull cast

def thrownValue (s : Text) : V := .primitive (.text s)

def catchPlan (p : Handler) (fs : Registry) (msg : Text) : Code Unit :=
  .read fun z =>
  .write ((Frame.mk z fs).write p.binder (thrownValue msg)).heap
    (.read fun w =>
      (expectTrue (decide (w.extra.read p.binder = some (thrownValue msg)))).bind fun _ =>
      (expectTrue (Harness.strict (.text msg) (.text p.expected))).bind fun _ =>
      .write z (.read fun out =>
        (expectTrue (decide (out.extra.read p.result = some .undef))).bind fun _ =>
        expectTrue (decide (out.extra.read p.binder = none))))

def Caught (p : Handler) (fs : Registry) (z : World) :=
  z.extra.read p.result = some .undef ∧
  ((Frame.mk z fs).write p.binder (thrownValue p.expected)).heap.extra.read
    p.binder = some (thrownValue p.expected) ∧
  Harness.strict (.text p.expected) (.text p.expected) = true ∧ z.extra.read p.binder = none

theorem catch_iff {p fs msg} :
    Runs machine (catchPlan p fs msg) h () t ↔
      msg = p.expected ∧ Caught p fs h ∧ t = h := by
  rw [catchPlan,Runs.read_iff,Runs.write_iff,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,bound,rest⟩
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp bound
    obtain ⟨_,_,matched,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨strict,_⟩ := (Confirms.test ..).run.mp matched
    have same := of_decide_eq_true strict
    injection same with eq
    subst msg
    rw [Runs.write_iff,Runs.read_iff,Runs.bind_iff] at last
    obtain ⟨_,_,assigned,absent⟩ := last
    obtain ⟨empty,rfl⟩ := (Confirms.test ..).run.mp assigned
    obtain ⟨free,done⟩ := (Confirms.test ..).run.mp absent
    exact ⟨rfl,⟨of_decide_eq_true empty,of_decide_eq_true ok,strict,of_decide_eq_true free⟩,done⟩
  rintro ⟨rfl,⟨empty,bound,strict,absent⟩,rfl⟩
  exact ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true bound,rfl⟩,
    .bind ((Confirms.test ..).run.mpr ⟨strict,rfl⟩)
      (.write (.read (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true empty,rfl⟩)
        ((Confirms.test ..).run.mpr ⟨decide_eq_true absent,rfl⟩))))⟩

end JsProof.Test262.StringCaseChecks.CasesFlow
