import Test262MathDualLoop
import Test262MathNaNLex

/-!
Admit symmetric integer bounds within the exact binary64 integer interval. The signed initial value and positive endpoint must agree in magnitude. The divisor, call order, negations, argument name and complete assertion are read from the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathDual
open JsProof.Values JsProof.Objects
open Compound.ArithmeticNumber (sum quotient)
open NumberOps (numerator scale)

open MathNaN.Read (take scalar assertion advance Words)

abbrev Tokens := MathNaN.Tokens
def lex := MathNaN.lex

structure Program where
  direct : Bool
  bound : Nat
  deriving Repr, Lean.ToExpr

def arm (name : String) (flip : Bool) : Words :=
  let neg : Words := if flip then [.minus] else []
  neg ++ [.word "Math",.dot,.word name,.lp] ++ neg ++ [.word "x",.rp]

def comparison (direct : Bool) (ts : Tokens) : Option Bool := do
  let args := arm "ceil" (!direct) ++ [.comma] ++ arm "floor" direct
  let ⟨.raw (.str _),_⟩::t ← take (assertion ++ args ++ [.comma]) ts | none
  let [] ← take [.rp,.semi,.rc] t | none
  return direct

def parse (ts : Tokens) : Option Program := do
  let ⟨.raw (.number n),_⟩::t ← take [.word "for",.lp,.word "var",.word "i",.eq,.minus] ts | none
  let ⟨.less,_⟩::t ← take [.semi,.word "i"] t | none
  let t ← advance "i" (← take [.number n,.semi] t)
  let ⟨.divide,_⟩::t ← take [.word "var",.word "x",.eq,.word "i"] t | none
  let (den,t) ← scalar t
  guard (den = Number.ofInt 10)
  let t ← take [.semi] t
  let direct ← comparison true t <|> comparison false t
  return ⟨direct,n⟩

def approved (p : Program) := decide (0 < p.bound ∧ p.bound ≤ 2^53)

structure Runs (p : Program) : Prop where
  positive : 0 < p.bound
  bounded : p.bound ≤ 2^53
  executed : Walk p.direct p.bound (-(p.bound:Int)) none (p.bound+p.bound)
    (some (tenth ((p.bound:Int)-1)))
  every : ∀ i : Int, -(p.bound:Int) ≤ i → i < p.bound → Iteration p.direct i

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    have pos := Int.ofNat_le.mpr b
    have neg := Int.neg_le_neg pos
    refine ⟨a,b,?_,?_⟩
    · have reached : -(p.bound:Int) + ((p.bound + p.bound:Nat):Int) = p.bound := by
        rw [Int.natCast_add,Int.neg_add_cancel_left]
      have run := walk p.direct _ none neg pos reached
      have bound : 0 < p.bound + p.bound := Nat.add_pos_left a _
      have endValue : last p.bound none (p.bound + p.bound) = some (tenth ((p.bound:Int)-1)) := by
        cases eq : p.bound + p.bound with
        | zero => rw [eq] at bound; cases bound
        | succ => rfl
      rw [endValue] at run
      exact run
    · intro i lo hi
      have lower := Int.le_trans neg lo
      exact iteration _ (within lower (Int.le_trans (Int.le_of_lt hi) pos))
        (within (Int.le_add_one lower) (Int.le_trans (Int.lt_iff_add_one_le.mp hi) pos))
  · exact fun q => ⟨q.positive,q.bounded⟩

end JsProof.Test262.MathDual
