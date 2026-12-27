import Test262RoundMV
import Test262StringForm

/-! A wide numeric literal is interpreted before the borrowed string
method runs. All permitted decimal choices must lead to the same
Number, the same displayed text and the same assertion on every heap. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringRoundMV
open Values (Datum Number Text)
open Objects
open Objects.Strings
open StringScripts (World operations)

structure Program where
  method : Form
  input : RoundMV.Literal
  expected : Datum
  deriving Lean.ToExpr

def check (p : Program) :=
  match RoundMV.evaluate p.input with
  | none => false
  | some n => match NumberText.render n with
    | none => false
    | some s => allowed s && Harness.same (p.method.answer s) p.expected

def Runs (p : Program) (n : Number) (s : Text) :=
  NumberText.render n = some s ∧
    NumericText.toNumber s = some (NumberText.canonical n) ∧
    Text.Representable s ∧ p.method.Answer s p.expected ∧
    ∀ h : World, Executes operations h (p.method.plan (.primitive (.number n)) [])
      ⟨.normal p.expected,h,[.text (.primitive (.number n)) (.normal s)]⟩

def Verified (p : Program) :=
  StringForm.library.Specified ∧
    ∃ n s, RoundMV.Stable p.input n ∧ Runs p n s ∧
      ∀ c x, RoundMV.Choice p.input.coefficient c →
        RoundMV.rounded p.input c x → Runs p x s

theorem number_text {n : Number} {s : Text} (render : NumberText.render n = some s)
    (valid : allowed s = true) (h : World) :
    toText operations h (.primitive (.number n)) = some (.normal s,h) := by
  have step : operations.codec.asText (.primitive (.number n)) = some (.normal s) := by
    change (NumberText.render n).bind (fun t =>
      if allowed t then some (Objects.Completion.normal t) else none) = _
    rw [render]
    exact ite_eq_left valid
  change (operations.codec.asText (.primitive (.number n))).map (fun d => (d,h)) = _
  rw [step]
  rfl

theorem runs {p : Program} (render : NumberText.render n = some s)
    (valid : allowed s = true) (same : Harness.same (p.method.answer s) p.expected = true) :
    Runs p n s := by
  have matchForm := Form.answer_iff.mp ((Harness.same_iff _ _).mp same)
  refine ⟨render,NumberText.roundtrip render,allowed_iff.mp valid,matchForm,?_⟩
  intro h
  exact run_iff.mp (Form.normal_iff.mpr
    ⟨rfl,s,number_text render valid h,allowed_iff.mp valid,matchForm,rfl⟩)

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check] at ok
  split at ok
  next => cases ok
  next n stable =>
    split at ok
    next => cases ok
    next s shown =>
      have fixed := RoundMV.evaluate_iff.mp stable
      obtain ⟨valid,same⟩ := (Bool.and_eq_true ..).mp ok
      have run := runs shown valid same
      refine ⟨StringForm.specified,n,s,fixed,run,?_⟩
      intro c x choice rounded
      cases RoundMV.choice_unique fixed choice rounded
      exact run

end JsProof.Test262.StringRoundMV
