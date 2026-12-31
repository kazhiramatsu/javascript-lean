import Test262SmTypedShell
import ObjectCompoundPower
import Test262CompoundNumbers
import ObjectTypedRegionLaws
import ObjectBufferSlots
import Test262Reflexivity

/-!
Only the two exponentiation calls are host parameters. Check exact binary64 representation of inputs and mathematical targets. Check the subsequent signed addends by actual binary64 sum and all element widths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPower
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)

open Objects.Compound.Power (Engine Inputs ExactAt)
open TypedArrays.Region (Constructed run Fault Extent)
open Compound.ArithmeticNumber (sum)


inductive Exponent where
  | signed | unsigned
  deriving Lean.ToExpr, DecidableEq

def Exponent.n : Exponent → Nat
  | .signed => 31
  | .unsigned => 32

inductive Shift where
  | zero | below | above | minusWidth | plusWidth
  deriving Lean.ToExpr, DecidableEq

structure Probe where
  length : Bool
  exponent : Exponent
  shift : Shift
  deriving Lean.ToExpr, DecidableEq

def meaning (x : Exponent) := 2^x.n
def raw (engine : Engine) (x : Exponent) := engine (.ofNat 2) (.ofNat x.n)
def Exact (engine : Engine) := ExactAt engine 2 31 ∧ ExactAt engine 2 32

theorem inputs (x : Exponent) : Inputs 2 x.n := by
  have bound : x.n ≤ 53 := by cases x <;> decide
  exact ⟨Number.natural_exact (by decide),Number.natural_exact (Nat.le_trans bound (by decide)),
    Number.natural_exact (Nat.pow_le_pow_right (by decide) bound)⟩

theorem exponent {engine : Engine} (ok : Exact engine) (x : Exponent) :
    raw engine x = Number.ofNat (meaning x) := by
  cases x with
  | signed => exact ok.1
  | unsigned => exact ok.2

def shifted (x : Number) (width : Nat) : Shift → Option Number
  | .zero => some x
  | .below => sum x (Number.ofNat 1).negate
  | .above => sum x (Number.ofNat 1)
  | .minusWidth => sum x (Number.ofNat width).negate
  | .plusWidth => sum x (Number.ofNat width)

def translated (n w : Nat) : Shift → Nat
  | .zero => n
  | .below => n-1
  | .above => n+1
  | .minusWidth => n-w
  | .plusWidth => n+w

def Probe.index (p : Probe) (e : Element) := translated (meaning p.exponent) e.bytes p.shift
def Probe.eval (p : Probe) (e : Element) (engine : Engine) :=
  shifted (raw engine p.exponent) e.bytes p.shift

theorem widths (e : Element) : e.bytes = 1 ∨ e.bytes = 2 ∨ e.bytes = 4 ∨ e.bytes = 8 := by
  cases e <;> decide

theorem bounded (p : Probe) (e : Element) : 0 < p.index e ∧ p.index e ≤ ArraySearch.limit := by
  obtain ⟨_,x,t⟩ := p
  change 0 < translated (meaning x) e.bytes t ∧ translated (meaning x) e.bytes t ≤ ArraySearch.limit
  rcases widths e with one|two|four|eight <;> first | rw [one] | rw [two] | rw [four] | rw [eight]
  all_goals cases x <;> cases t <;> decide

set_option maxHeartbeats 1600000
theorem rounded (x : Exponent) (t : Shift) (e : Element) :
    shifted (.ofNat (meaning x)) e.bytes t = some (.ofNat (translated (meaning x) e.bytes t)) := by
  rcases widths e with one|two|four|eight <;> first | rw [one] | rw [two] | rw [four] | rw [eight]
  all_goals cases x <;> cases t <;> kernel_rfl

theorem calculated {engine} (ok : Exact engine) (p : Probe) (e : Element) :
    p.eval e engine = some (.ofNat (p.index e)) ∧
    DataViews.toIndex (.ofNat (p.index e)) = .ok (p.index e) ∧ 0 < p.index e := by
  have size := bounded p e
  exact ⟨by rw [Probe.eval,exponent ok];exact rounded _ _ _,DataViews.index_natural size.2,size.1⟩

end JsProof.Test262.SmTypedPower
