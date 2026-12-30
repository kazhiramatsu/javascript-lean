import Test262HarnessRelativeError
import Test262DateRelativeRead
import Test262CompoundNumbers
import Test262HarnessSelfAtom

/-!
UTC. A non-ISO string is not assumed to cause an invalid Date. Every clipped parse result is admitted and the strict comparison against NaN fails in all cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessRelative
open Objects Objects.Dates
open Values (Text Number)
open GeneratorMeta (unpack guarded ascii V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := HarnessSelf.lex

inductive Failure where
  | unequal (input : Input) (expected : Int)
  | againstNaN (source : Text)
  deriving Repr, Lean.ToExpr

def answer : Epoch → Number
  | .finite n => .ofInt n
  | .invalid => .nan

inductive Adjust : Epoch → Number → Prop where
  | valid (offset : ReadUTC .offset (.finite n) (.finite 0))
      (scale : DateExpr.Evaluated [] DateRelative.multiply 0)
      (minus : DateExpr.Evaluated [] (DateRelative.subtract n) n) : Adjust (.finite n) (.ofInt n)
  | bad (offset : ReadUTC .offset .invalid .invalid)
      (scale : Compound.ArithmeticNumber.product .nan (.ofNat 60000) = some .nan)
      (minus : Compound.ArithmeticNumber.sum .nan (Number.nan.negate) = some .nan) :
      Adjust .invalid .nan

theorem adjusted {e : Epoch} (ok : e.Valid) : Adjust e (answer e) := by
  cases e with
  | invalid => exact .bad .badOffset rfl rfl
  | finite n =>
    have fit : exact n = true := decide_eq_true
      ⟨Int.le_trans (by decide : (-9007199254740991 : Int) ≤ -limit) ok.1,
        Int.le_trans ok.2 (by decide : limit ≤ 9007199254740991)⟩
    exact .valid .offset DateRelative.scaled (DateRelative.relative fit)

theorem nan_never (x : Number) : x.strictEqual .nan = false := by
  rw [Number.strictEqual]
  cases x.isNaN <;> rfl

def Failure.ok : Failure → Bool
  | .againstNaN _ => true
  | .unequal arg x =>
    match arg.eval with
    | none => false
    | some e => exact x && !(answer e).strictEqual (.ofInt x)

structure Parser where
  run : Text → Epoch
  clipped : ∀ s, (run s).Valid

inductive Realized (host : Parser) : Failure → Epoch → Number → Prop where
  | numeric (ok : Construct arg e) : Realized host (.unequal arg x) e (.ofInt x)
  | parsed (s) : Realized host (.againstNaN s) (host.run s) .nan

theorem mismatch (host : Parser) {a : Failure} (ok : a.ok = true) :
    ∃ e expected, Realized host a e expected ∧ e.Valid ∧
      Adjust e (answer e) ∧ (answer e).strictEqual expected = false := by
  cases a with
  | againstNaN s =>
    exact ⟨_,_,.parsed s,host.clipped s,adjusted (host.clipped s),nan_never _⟩
  | unequal arg x =>
    rw [Failure.ok] at ok
    cases result : arg.eval with
    | none => rw [result] at ok;cases ok
    | some e =>
      rw [result] at ok
      obtain ⟨made,valid⟩ := construct result
      have ne : (!(answer e).strictEqual (.ofInt x)) = true := (Bool.and_eq_true_iff.mp ok).2
      refine ⟨e,_,.numeric made,valid,adjusted valid,?_⟩
      cases cmp : (answer e).strictEqual (.ofInt x) with
      | false => rfl
      | true => rw [cmp] at ne;cases ne

end JsProof.Test262.HarnessRelative
