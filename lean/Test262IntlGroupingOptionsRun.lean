import Test262IntlGroupingOptionsRead
import Test262IntlGroupingOptionsCoerce

/-!
Tie each assertion to the corresponding GetBooleanOrStringNumberFormatOption,
including shared conversion, exact abrupt boundary and fresh result slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlGroupingOptions
open Values Objects


open Intl.GroupingOptions
open Intl.Grouping (result)
open Intl.Options (ascii)

def answer (q : Query) := (resolve q.compact q.input).map result

def check (q : Query) := valid q.input && decide (answer q = q.expected.map Input.value)

structure Checked (q : Query) : Prop where
  conversion : Converted q.input
  reads : Resolved q.compact q.input (resolve q.compact q.input)
  assertion : answer q = q.expected.map Input.value
  failure : q.expected = none →
    resolve q.compact q.input = none ∧ q.input.needsText ∧
    schedule none ++ ["signDisplay"] = Intl.Options.names .number
  success : ∀ expected, q.expected = some expected →
    Intl.ResultField.Fresh "useGrouping" (some expected.value) ∧
    schedule (resolve q.compact q.input) = Intl.Options.names .number

theorem checked {q : Query} (ok : check q = true) : Checked q := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have reads := resolved q.compact q.input
  have eq := ok.2
  refine ⟨converted ok.1,reads,eq,?_,?_⟩
  · intro bad
    rw [answer,bad] at eq
    cases out : resolve q.compact q.input with
    | none => exact ⟨rfl,(reads.rejected out).1,stops⟩
    | some => rw [out] at eq; cases eq
  · intro x accepted
    rw [answer,accepted] at eq
    cases out : resolve q.compact q.input with
    | none => rw [out] at eq;cases eq
    | some m =>
      rw [out] at eq
      have same : result m = x.value := Option.some.inj eq
      rw [← same]
      exact ⟨reads.returned m out,rfl⟩

inductive Sequence : Program → Prop where
  | done : Sequence []
  | step : Checked q → Sequence xs → Sequence (q::xs)

theorem sequence {p : Program} (ok : p.all check = true) : Sequence p := by
  induction p with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (checked ok.1) (ih ok.2)

def verify (p : Program) := decide (p.length = 18 ∨ p.length = 20) && p.all check

structure Passed (p : Program) : Prop where
  count : p.length = 18 ∨ p.length = 20
  decimal : NumericText.toNumber (ascii "42") = some (.ofNat 42)
  assertions : Sequence p

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,numeral.1,sequence ok.2⟩

end JsProof.Test262.IntlGroupingOptions
