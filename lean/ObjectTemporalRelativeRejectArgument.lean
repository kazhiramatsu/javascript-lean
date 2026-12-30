import ObjectTemporalRejectStringsRange

/-!
GetTemporalRelativeToOption reads a calendar property before date fields
on records. Primitive strings instead use both permitted date-time goals.
CalendarId.Host supplies the same upper bound used for factory rejections.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RelativeReject
open Values (Number Text)
open Values (Text)

inductive Form where
  | string | calendar
  deriving Repr, DecidableEq, Lean.ToExpr

/-- A string must pass one of the two TemporalDateTimeString goals. The
plain branch discards its time before the date range check. The zoned
branch requires a zone annotation. This is an upper bound on admission. -/
def admits (env : CalendarId.Host) (s : Text) :=
  RejectStrings.possible env .date s || RejectStrings.possible env .zonedDateTime s

def fails (form : Form) (s : Text) :=
  match form with
  | .string => !admits CalendarId.all s
  | .calendar => !CalendarId.mayResolve true s

def Denied (env : CalendarId.Host) (form : Form) (s : Text) :=
  match form with
  | .string => admits env s = false
  | .calendar => ¬ CalendarId.Accepts env true s

theorem denied {form s} (bad : fails form s = true) (env : CalendarId.Host) :
    Denied env form s := by
  cases form with
  | calendar =>
    rw [fails,Bool.not_eq_true'] at bad
    exact CalendarId.denied bad env
  | string =>
    change admits env s = false
    simp only [fails,admits,Bool.not_eq_true',Bool.or_eq_false_iff] at bad
    unfold admits
    rw [RejectStrings.excluded (f := .date) (s := s) (by rw [RejectStrings.fails,Bool.not_eq_true']; exact bad.1) env,
      RejectStrings.excluded (f := .zonedDateTime) (s := s) (by rw [RejectStrings.fails,Bool.not_eq_true']; exact bad.2) env]
    rfl

/-- No result-producing continuation can be reached, even if both
operands of Duration.compare have the same components. -/
def dispatch (env : CalendarId.Host) (form : Form) (s : Text) (abrupt normal : α) :=
  if form = .calendar then
    if CalendarId.mayResolve true s then normal else abrupt
  else if admits env s then normal else abrupt

theorem stops {form s} (bad : fails form s = true) (env : CalendarId.Host) (abrupt normal : α) :
    dispatch env form s abrupt normal = abrupt := by
  cases form with
  | calendar =>
    rw [fails,Bool.not_eq_true'] at bad
    simp only [dispatch,bad,ite_true,Bool.false_eq_true,ite_false]
  | string =>
    have reject : admits env s = false := denied bad env
    simp only [dispatch,reject,reduceCtorEq,ite_false,Bool.false_eq_true]

end JsProof.Objects.Temporal.RelativeReject
