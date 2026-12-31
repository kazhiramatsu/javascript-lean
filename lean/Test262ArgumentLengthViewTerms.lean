import Test262ArgumentLengthViewLanguage
import ObjectCountedLoop

/-! Use the same Number comparison and increment rules as a counted Script loop. The local induction variable does not escape the inner call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

structure Count where
  size : Nat
  direct : Nat
  computed : Nat
  deriving Lean.ToExpr

structure Transfer where
  extra : Nat
  direct : Nat
  computed : Nat
  initial : Text
  first : Text
  stop : Nat
  deriving Lean.ToExpr

structure View where
  second : Nat
  expected : Text
  deriving Lean.ToExpr

structure Program where
  localCount : Count
  apply : Transfer
  join : View
  locale : View
  deriving Lean.ToExpr

inductive Loop (h : Store) (stop : Nat) : Nat → Prop where
  | stopHere : CountedLoop.compare i stop = false → Loop h stop i
  | next :
    CountedLoop.compare i stop = true →
    Get inert h 6 (indexKey i) (.object 6) 1 (.normal .undef,h) →
    CountedLoop.Increment i → Loop h stop (i+1) → Loop h stop i

theorem loop (strict x n) (room : n+1 ≤ Arrays.maxLength) (offset rest last)
    (length : offset + rest = last) (enough : last ≤ n) :
    Loop (entered strict x n) (last+1) (offset+1) := by
  have bound := Nat.le_trans (Nat.succ_le_succ enough)
    (Nat.le_trans room (show Arrays.maxLength ≤ 2^53 from by decide))
  induction rest generalizing offset with
  | zero =>
    have eq : offset = last := length
    rw [eq]
    apply Loop.stopHere
    rw [CountedLoop.compare,Values.Number.natural_lt bound bound]
    exact decide_eq_false (Nat.lt_irrefl _)
  | succ rest ih =>
    have smaller : offset < last := by rw [← length]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have below := Nat.succ_lt_succ smaller
    refine .next ?_ ?_ (CountedLoop.exact_increment (Nat.le_trans below bound)) ?_
    · rw [CountedLoop.compare,Values.Number.natural_lt (Nat.le_trans (Nat.le_of_lt below) bound) bound]
      exact decide_eq_true below
    · exact reads_cell strict x n _ _ room (Nat.succ_lt_succ (Nat.lt_of_lt_of_le smaller enough))
        (filled x n offset (Nat.lt_of_lt_of_le smaller enough))
    · exact ih (offset+1) (by rw [Nat.succ_add]; exact length)

end JsProof.Test262.ArgumentLengthView
