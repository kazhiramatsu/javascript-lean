import Test262StringReplaceMathRead
import Test262Source

/-! Diagnostic only. The source can return normally after a mismatch
or before any assertion, provided the host failure is catchable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceMath
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open Strings.Build (copies copies_length copies_valid)
open Objects.Compound.Power (Engine ExactAt Inputs)

def Report (p : Program) :=
  p = focus ∧ Calculation (ones (2^20)) template output (2^20) ∧
    output.length = 34359738368 ∧ 34359738368 ≠ 68719476736 ∧
    (∀ engine, ExactAt engine 2 36 → Inputs 2 36 ∧
      Harness.same (actual output) (expected engine) = false ∧
      ¬Harness.Returns (some true) (actual output) (expected engine) ∧
      Handled engine (.ok output) .test262Error ⟨some output,some false⟩) ∧
    ∀ engine e, Handled engine (.error e) (.prior e) {}

theorem report {p : Program} (ok : check p = true) : Report p := by
  refine ⟨of_decide_eq_true ok,calculated,exact_length,by decide,?_,before_assignment⟩
  intro engine exact
  obtain ⟨inputs,different,failed⟩ := distinct exact
  exact ⟨inputs,different,failed,assertion_caught exact⟩

def Mismatch (strict : Bool) (effective : String) : Prop :=
  ∃ header body p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ parse body = some p ∧ Report p

theorem mismatch {src header body : String} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (read : parse body = some p) (ok : check p = true)
    (strict : Bool) : Mismatch strict (script strict src) :=
  ⟨header,body,p,congrArg (script strict) bind,comment,read,report ok⟩

end JsProof.Test262.StringReplaceMath
