import ObjectIntlDigitsAccess
import ObjectTemporalDuration
import ObjectIteratorProposalNumbers

/-!
ECMA-402 (2026) §§13.5.2–5. Convert plain, unbranded objects with Number or undefined duration properties. Other property values are outside this projection. Distinguish an absent unit from a present zero. Reuse exact binary64 integrality and the shared Temporal sign and nanosecond bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values (Number Text)
open Digits.Access (Entries literal peek)
open Iteration.Proposal (integer integral)
open JsProof.Test262.NumberOps (Exact)
abbrev Record := Temporal.Duration

inductive Axis where
  | days | hours | microseconds | milliseconds | minutes | months | nanoseconds | seconds | weeks | years
  deriving Repr, DecidableEq, Lean.ToExpr

def Axis.name : Axis → String
  | .days => "days"
  | .hours => "hours"
  | .microseconds => "microseconds"
  | .milliseconds => "milliseconds"
  | .minutes => "minutes"
  | .months => "months"
  | .nanoseconds => "nanoseconds"
  | .seconds => "seconds"
  | .weeks => "weeks"
  | .years => "years"

/-- The observable Get order is independent of significance. -/
def order : List Axis :=
  [.days,.hours,.microseconds,.milliseconds,.minutes,.months,.nanoseconds,.seconds,.weeks,.years]

def Axis.put (k : Axis) (d : Record) (v : Int) : Record := match k with
  | .days => {d with days:=v}
  | .hours => {d with hours:=v}
  | .microseconds => {d with microseconds:=v}
  | .milliseconds => {d with milliseconds:=v}
  | .minutes => {d with minutes:=v}
  | .months => {d with months:=v}
  | .nanoseconds => {d with nanoseconds:=v}
  | .seconds => {d with seconds:=v}
  | .weeks => {d with weeks:=v}
  | .years => {d with years:=v}

inductive Fault where
  | typeError | rangeError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Reason where
  | wrongKind
  | textInput
  | missing
  | nonIntegral (axis : Axis)
  | invalid (fields : Record)
  deriving Repr, DecidableEq, Lean.ToExpr

def Reason.fault : Reason → Fault
  | .wrongKind | .missing => .typeError
  | _ => .rangeError

abbrev Verdict := Except Reason Record
structure Report where
  reads : List Axis
  result : Verdict
  deriving Repr

def Report.before (k : Axis) (report : Report) := {report with reads:=k::report.reads}

def finish (d : Record) (seen : Bool) : Verdict :=
  if seen then if d.valid then .ok d else .error (.invalid d)
  else .error .missing

def convert (o : Object) : List Axis → Record → Bool → Option Report
  | [],d,seen => some ⟨[],finish d seen⟩
  | k::ks,d,seen => match peek o k.name with
    | .primitive .undef => (convert o ks d seen).map (Report.before k)
    | .primitive (.number n) => match integer (.number n) with
      | none => some ⟨[k],.error (.nonIntegral k)⟩
      | some z => (convert o ks (k.put d z) true).map (Report.before k)
    | _ => none

def evaluate (entries : Entries) : Option Report := convert (literal entries) order {} false

inductive Completed : Record → Bool → Verdict → Prop where
  | missing : Completed d false (.error .missing)
  | invalid : d.valid = false → Completed d true (.error (.invalid d))
  | accepted : d.valid = true → Completed d true (.ok d)

inductive Converted (o : Object) : List Axis → Record → Bool → Report → Prop where
  | exhausted : Completed d seen result → Converted o [] d seen ⟨[],result⟩
  | skip : peek o k.name = .undef → Converted o ks d seen rest →
      Converted o (k::ks) d seen (rest.before k)
  | set : peek o k.name = .primitive (.number n) → Exact (.number n) z →
      Converted o ks (k.put d z) true rest → Converted o (k::ks) d seen (rest.before k)
  | abrupt : peek o k.name = .primitive (.number n) → (∀ z, ¬ Exact (.number n) z) →
      Converted o (k::ks) d seen ⟨[k],.error (.nonIntegral k)⟩

theorem completed (d : Record) (seen : Bool) : Completed d seen (finish d seen) := by
  cases seen with
  | false => exact .missing
  | true =>
    cases ok : d.valid with
    | true => rw [finish,ok]; exact .accepted ok
    | false => rw [finish,ok]; exact .invalid ok

theorem converted {o axes d seen r} (ok : convert o axes d seen = some r) :
    Converted o axes d seen r := by
  induction axes generalizing d seen r with
  | nil => cases ok; exact .exhausted (completed _ _)
  | cons k ks ih =>
    rw [convert] at ok
    cases value : peek o k.name with
    | primitive x =>
      rw [value] at ok
      cases x with
      | undef =>
        cases hit : convert o ks d seen with
        | none => rw [hit] at ok; cases ok
        | some tail => rw [hit] at ok; cases ok; exact .skip value (ih hit)
      | number n =>
        dsimp only at ok
        cases exactValue : integer (.number n) with
        | none =>
          rw [exactValue] at ok
          cases ok
          refine .abrupt value (fun z eq => ?_)
          have accepted := integral.mpr eq
          rw [exactValue] at accepted
          cases accepted
        | some z =>
          rw [exactValue] at ok
          dsimp only at ok
          cases hit : convert o ks (k.put d z) true with
          | none => rw [hit] at ok; cases ok
          | some tail => rw [hit] at ok; cases ok; exact .set value (integral.mp exactValue) (ih hit)
      | _ => cases ok
    | _ => rw [value] at ok; cases ok

end JsProof.Objects.Intl.Duration
