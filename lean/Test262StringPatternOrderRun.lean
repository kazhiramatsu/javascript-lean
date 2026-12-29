import Test262StringPatternOrderSetup

set_option backward.match.sparseCases false
namespace JsProof.Test262.StringPatternOrder
open Objects
open StringScripts (State)
open Values (Text)

inductive Expected where
  | returned (s : Text)
  | caught (s : Text)
  deriving Lean.ToExpr

structure Program where
  setup : Setup
  expected : Expected
  deriving Lean.ToExpr

def accepts (out : Strings.Functional.Trace State) : Expected → Bool
  | .returned s => decide (out.result = .normal s)
  | .caught s => decide (out.result = .throwValue (.primitive (.text s))) && out.attempted.isEmpty

inductive Observed (out : Strings.Functional.Trace State) : Expected → Prop where
  | value : out.result = .normal s → Observed out (.returned s)
  | thrown : out.result = .throwValue (.primitive (.text s)) → out.attempted = [] →
      Observed out (.caught s)

theorem observed (ok : accepts out e = true) : Observed out e := by
  cases e with
  | returned => exact .value (of_decide_eq_true ok)
  | caught =>
    rw [accepts,Bool.and_eq_true] at ok
    refine .thrown (of_decide_eq_true ok.1) ?_
    cases eq : out.attempted with
    | nil => rfl
    | cons => rw [eq] at ok;cases ok.2

def check (p : Program) :=
  match run p.setup with
  | some out => accepts out p.expected
  | none => false

def Verified (p : Program) :=
  ∃ out, Runs p.setup out ∧ Observed out p.expected

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next out ran => exact ⟨out,runs ran,observed ok⟩
  next => cases ok

end JsProof.Test262.StringPatternOrder
