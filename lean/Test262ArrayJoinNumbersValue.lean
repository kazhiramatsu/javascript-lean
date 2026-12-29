import Test262NumberTextWitness
import Test262ObjectBoxEffects

/-!
The sign of a decimal literal is applied after rounding, including at
zero. A 21-digit integer is accepted only with a final zero, which is
not significant for RoundMVResult. Separately evaluate binary64 addition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinNumbers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Values.Binary64
set_option exponentiation.threshold 4096

inductive Literal where
  | nan
  | infinity (neg : Bool)
  | integer (neg : Bool) (digits : Nat)
  | fraction (neg : Bool) (coeff : Nat) (power : Int)
  deriving Repr, Lean.ToExpr

inductive Expression where
  | literal (x : Literal)
  | sum (x y : Literal)
  deriving Repr, Lean.ToExpr

def Limited (n : Nat) := n < 10^20 ∨ (n/10 < 10^20 ∧ n%10 = 0)

theorem significant {n : Nat} (ok : Limited n) :
    ∃ c e : Nat, c < 10^20 ∧ n = c * 10^e := by
  rcases ok with small | ⟨small,zero⟩
  · exact ⟨n,0,small,by rw [Nat.pow_zero,Nat.mul_one]⟩
  · refine ⟨n/10,1,small,?_⟩
    have eq := Nat.div_add_mod n 10
    rw [zero,Nat.add_zero,Nat.mul_comm] at eq
    exact eq.symm

def Literal.eval : Literal → Option Number
  | .nan => some .nan
  | .infinity neg => some (if neg then .negInfinity else .posInfinity)
  | .integer neg n => do
    guard (decide (n < 10^20 ∨ (n/10 < 10^20 ∧ n%10 = 0)))
    Decimal.ofRatio neg n 1
  | .fraction neg c p => Decimal.ofParts neg c p

def Expression.eval : Expression → Option Number
  | .literal x => x.eval
  | .sum x y => do ObjectBox.numeric false (← x.eval) (← y.eval)

inductive Denotes : Literal → Number → Prop where
  | nan : Denotes .nan .nan
  | infinity : Denotes (.infinity neg) (if neg then .negInfinity else .posInfinity)
  | integer : (∃ c e : Nat, c < 10^20 ∧ n = c * 10^e) → Decimal.Rounded neg n 1 v →
      Denotes (.integer neg n) v
  | fraction : c < 10^20 → p.natAbs ≤ 4096 →
      Decimal.Rounded neg (Decimal.parts c p).1 (Decimal.parts c p).2 v →
      Denotes (.fraction neg c p) v

def Sum (a b n : Number) : Prop :=
  ∃ x y, NumberOps.numerator (.number a) = some x ∧
    NumberOps.numerator (.number b) = some y ∧ Decimal.Rounded
      (decide (x+y < 0) || ((x+y).natAbs == 0 && ObjectBox.sign a && ObjectBox.sign b))
      (x+y).natAbs NumberOps.scale n

inductive Evaluated : Expression → Number → Prop where
  | literal : Denotes x n → Evaluated (.literal x) n
  | sum : Denotes x a → Denotes y b → Sum a b n →
      Evaluated (.sum x y) n

theorem denotes {x : Literal} {n} (yes : x.eval = some n) : Denotes x n := by
  cases x with
  | nan => cases yes;exact .nan
  | infinity => cases yes;exact .infinity
  | integer neg n =>
    obtain ⟨_,ok,read⟩ := unpack yes
    exact .integer (significant (show n < 10^20 ∨ (n/10 < 10^20 ∧ n%10 = 0) from of_decide_eq_true (guarded ok))) ((Decimal.ofRatio_iff ..).mp read)
  | fraction =>
    obtain ⟨small,bound,read⟩ := (Decimal.ofParts_iff ..).mp yes
    exact .fraction small bound read

theorem evaluated {x : Expression} {n} (yes : x.eval = some n) : Evaluated x n := by
  cases x with
  | literal => exact .literal (denotes yes)
  | sum =>
    obtain ⟨_,a,rest⟩ := unpack yes
    obtain ⟨_,b,eq⟩ := unpack rest
    exact .sum (denotes a) (denotes b) (ObjectBox.sum_rounded eq)

structure Row where
  source : Expression
  value : Number
  expected : Text
  deriving Repr, Lean.ToExpr

def Row.check (r : Row) :=
  decide (r.source.eval = some r.value) &&
    decide (r.expected.length ≤ 128) && NumberText.Witness.accepts r.value r.expected

structure Valid (r : Row) : Prop where
  expression : Evaluated r.source r.value
  width : r.expected.length ≤ 128
  text : NumberText.spelling r.value = r.expected
  roundtrip : NumericText.toNumber r.expected = some (NumberText.canonical r.value)
  shortest : ∀ b m, r.value = .signed b m → 0 < m.val → m.val < infinity →
    ∃ q, NumberText.ShortestDecimal m.val q ∧ r.expected = NumberText.signed b (NumberText.layout q)

theorem valid {r : Row} (yes : r.check = true) : Valid r := by
  rw [Row.check,Bool.and_eq_true,Bool.and_eq_true] at yes
  obtain ⟨shown,back⟩ := NumberText.render_iff.mp (NumberText.Witness.rendered yes.2)
  refine ⟨evaluated (of_decide_eq_true yes.1.1),of_decide_eq_true yes.1.2,shown,back,?_⟩
  intro b m eq positive regular
  exact NumberText.Witness.finite_shortest positive regular (eq ▸ yes.2)

end JsProof.Test262.ArrayJoinNumbers
