import ObjectIntlRoundDecimal
import ObjectIntlRoundChoice

/-!
ECMA-402 §16.5.8–9. A positive grid unit is step × 10^(down−up).
For significant precision we use unit step, then normalize a carry into the
next decade before removing trailing zeros. The prefix zero padding is for
minimumIntegerDigits. Minus signs remain present on rounded zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Values (Text)

structure Grid where
  up : Nat
  down : Nat
  step : Nat
  deriving Repr, Lean.ToExpr

def Grid.num (g : Grid) (x : Decimal) := x.coefficient * 10^g.up
def Grid.den (g : Grid) (x : Decimal) := x.denominator * 10^g.down * g.step
def Grid.pick (g : Grid) (mode : Mode) (x : Decimal) :=
  Round.pick (mode.unsigned x.negative) (g.num x) (g.den x)

theorem Grid.positive {g : Grid} (step : 0 < g.step) (x : Decimal) : 0 < g.den x :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) step

def significant (p : Nat) (x : Decimal) : Grid :=
  if x.coefficient = 0 then ⟨p-1,0,1⟩ else
    let k := (decimal x.coefficient).length
    ⟨x.places + p - k,k - (x.places + p),1⟩

def fixed (prec step : Nat) : Grid := ⟨prec,0,step⟩

structure Raw where
  digits : Nat
  up : Nat
  down : Nat
  cut : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

/-- Compare the signed exponents without truncating a subtraction. -/
def Raw.finer (x y : Raw) := decide (x.down + y.up < y.down + x.up)

def toFixed (prec step cut q : Nat) : Raw := ⟨q * step,prec,0,cut⟩

def toPrecision (g : Grid) (prec cut q : Nat) : Raw :=
  if q = 10^prec then
    ⟨q / 10,g.up - 1,if g.up = 0 then g.down+1 else g.down,cut⟩
  else ⟨q,g.up,g.down,cut⟩

def trim : Nat → Text → Text
  | n+1,48::t => trim n t
  | _,t => t

structure Body where
  whole : Text
  fraction : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def Body.code (b : Body) := b.whole ++ point b.fraction

def Raw.layout (count : Nat) (drop : Bool) (x : Raw) : Body :=
  let ds := decimal (x.digits * 10^x.down)
  let padded := List.replicate (count + x.up - ds.length) 48 ++ ds
  let pos := padded.length - x.up
  let fraction := (trim x.cut (padded.drop pos).reverse).reverse
  ⟨padded.take pos,if drop && fraction.all (fun u => decide (u = 48)) then [] else fraction⟩

def Body.wellFormed (b : Body) := valid b.whole && b.fraction.all digit
def Body.WellFormed (b : Body) :=
  b.whole ≠ [] ∧ DigitsOf b.whole ∧ DigitsOf b.fraction

theorem Body.sound {b} (ok : Body.wellFormed b = true) : Body.WellFormed b := by
  rw [wellFormed,valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨?_,digitsOf ok.1.2,digitsOf ok.2⟩
  intro e
  rw [e] at ok
  cases ok.1.1

end JsProof.Objects.Intl.Round
