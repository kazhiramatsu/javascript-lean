import FlowClassStringCaseGuard
import FlowSeries

/-! A row boundary can occur after any statement, including a
    binding or borrowed method transfer. In either mode the next
    command sees the complete state returned by that prefix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseLegacy.CaseFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect methods models)
open StringMethodLoan (Resolved)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
open Strings.Casing (Direction)
open Strings.LocaleCase (admitted)
open Flow.UnicodeSchedule (applyCase allPoints)
open Values (Text)

def Trace (mode : Bool) (h : World) (xs : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (command mode) xs) h)
    (Flow.VM.start (.done ()) t)

theorem append {mode h xs ys t} :
    Trace mode h (xs ++ ys) t ↔ ∃ u, Trace mode h xs u ∧ Trace mode u ys t :=
  Flow.Series.trace_append

theorem trace_iff {h xs t} : Trace false h xs t ↔ Runs h xs t := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · intro ran
    induction xs generalizing h with
    | nil => cases ran; exact .nil
    | cons x xs ih =>
      obtain ⟨_,first,tail⟩ := Flow.Series.cons.mp ran
      exact .cons (step_iff.mp first) (ih tail)
  intro ran
  induction ran with
  | nil => exact .done
  | cons first _ ih => exact Flow.Series.cons.mpr ⟨_,step_iff.mpr first,ih⟩

theorem locale_trace_iff {h xs t} : Trace true h xs t ↔ StringLocaleLegacy.Runs h xs t := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · intro ran
    induction xs generalizing h with
    | nil => cases ran; exact .nil
    | cons x xs ih =>
      obtain ⟨_,first,tail⟩ := Flow.Series.cons.mp ran
      exact .cons (locale_step_iff.mp first) (ih tail)
  intro ran
  induction ran with
  | nil => exact .done
  | cons first _ ih => exact Flow.Series.cons.mpr ⟨_,locale_step_iff.mpr first,ih⟩

end JsProof.Test262.StringCaseLegacy.CaseFlow
