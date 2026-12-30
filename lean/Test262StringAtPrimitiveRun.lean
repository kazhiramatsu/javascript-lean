import Test262StringAtPrimitiveValue

/-! The rows observe independent closed arguments on one immutable
string. Quantification for a function-valued index includes every
source or native spelling retaining the parameter-list opener. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.StringAtPrimitive
open Objects
open Values (Datum Text)
open StringScripts (World State)
open StringFunctionText (start fn heap)
open CallableNumeric (Marked)

structure Test where
  argument : Option Value
  expected : Datum
  deriving Lean.ToExpr

structure Program where
  kind : Text
  input : Text
  rows : List Test
  deriving Lean.ToExpr

def Test.check (s : Text) (q : Test) : Bool :=
  match q.argument with
  | none => decide (headUnit s = q.expected)
  | some v =>
    match run s v with
    | none => false
    | some tr => decide (tr.result = .normal q.expected)

inductive Result (s : Text) (d : Datum) : Option Value → Prop where
  | expr : Evaluated s v tr → tr.result = .normal d → Result s d (some v)
  | callable : StringOverride.Declared start fn StringFunctionText.prototype heap →
    (∀ source, Marked source →
      Strings.Executes (ops source) heap (method.plan (string s) [.object fn])
        ⟨.normal d,heap,events s⟩) → Result s d none

def Performed (s : Text) (q : Test) :=
  StringCalls.Lookup start method (string s) start ∧ Result s q.expected q.argument

theorem performed (ok : Test.check s q = true) (valid : Strings.allowed s = true) :
    Performed s q := by
  refine ⟨callee s,?_⟩
  unfold Test.check at ok
  split at ok
  next no =>
    rw [no,← of_decide_eq_true ok]
    exact .callable StringFunctionText.allocated (fun _ mark => callable_at valid mark)
  next x yes =>
    rw [yes]
    split at ok
    next => cases ok
    next tr ran => exact .expr (evaluated ran) (of_decide_eq_true ok)

def check (p : Program) := decide (p.kind = typeofMethod) && Strings.allowed p.input &&
  p.rows.all (Test.check p.input)

def Verified (p : Program) :=
  Typeof ∧ p.kind = functionText ∧ ∀ q, q ∈ p.rows → Performed p.input q

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨available,(of_decide_eq_true ok.1.1).trans available.result,?_⟩
  intro q mem
  apply performed _ ok.1.2
  have go : ∀ xs : List Test, q ∈ xs → xs.all (Test.check p.input) = true →
      Test.check p.input q = true := by
    intro xs seen good
    induction seen with
    | head =>
      rw [List.all_cons,Bool.and_eq_true] at good
      exact good.1
    | tail _ _ ih =>
      rw [List.all_cons,Bool.and_eq_true] at good
      exact ih good.2
  exact go _ mem ok.2

end JsProof.Test262.StringAtPrimitive
