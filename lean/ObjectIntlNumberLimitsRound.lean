import Test262Decimal
import Test262Reflexivity

/-!
ECMA-262 (2026) §§6.1.6.1, 7.1.4.1.3.
The two integer magnitudes have 309 significant decimal digits.
Both permitted 20-digit results and the exact conversion are checked
against the existing all-binary64 nearest/ties-to-even relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberLimits
open Values
open Test262.Decimal (Rounded ofRatio_iff maxValue scale)

set_option exponentiation.threshold 4096

inductive Side where
  | boundary | below
  deriving DecidableEq, Repr, Lean.ToExpr

def ceiling := 2^1024
def maximum := ceiling - 2^971
def midpoint := ceiling - 2^970
def Side.value : Side → Nat
  | .boundary => midpoint
  | .below => midpoint - 1

def Side.expected : Side → Bool
  | .boundary => true
  | .below => false

def Side.rounded (high : Bool) : Number :=
  if high then .posInfinity else maxValue

/-- The extra 2^1024 endpoint has an even significand. -/
structure Cutoff : Prop where
  finite : maxValue.finiteUnits = some (false,maximum * scale)
  even : 2 * midpoint = maximum + ceiling
  tie : Rounded false midpoint 1 .posInfinity
  previous : Rounded false (midpoint - 1) 1 maxValue

theorem cutoff : Cutoff := by
  refine ⟨?_,?_,(ofRatio_iff ..).mp ?_,(ofRatio_iff ..).mp ?_⟩ <;> kernel_rfl

/-- For these positive integers neither endpoint has a leading or
trailing zero. The scale at the 20th decimal position is 10^289. -/
def unit20 := 10^(309-20)
def leading (n : Nat) := n / unit20
def option (n : Nat) (up : Bool) := (leading n + if up then 1 else 0) * unit20

structure Wide (n : Nat) : Prop where
  minimum : 10^308 ≤ n
  maximum : n < 10^309
  final : n % 10 ≠ 0
  twenty : 10^19 ≤ leading n ∧ leading n < 10^20
  remainder : 0 < n % unit20
  down : option n false + n % unit20 = n
  up : option n true = option n false + unit20

theorem wide (s : Side) : Wide s.value := by
  cases s <;>
    refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel

theorem same_leading : leading Side.below.value = leading Side.boundary.value := by
  kernel_rfl

theorem same_options (b : Bool) :
    option Side.below.value b = option Side.boundary.value b := by
  rw [option,same_leading];rfl

theorem brackets (s : Side) :
    option s.value false < midpoint ∧ midpoint < option s.value true := by
  cases s <;> decide +kernel

theorem nearest (s : Side) (up : Bool) :
    Rounded false (option s.value up) 1 (Side.rounded up) := by
  apply (ofRatio_iff ..).mp
  cases s <;> cases up <;> kernel_rfl

theorem only {s : Side} {up : Bool} {out : Number}
    (ok : Rounded false (option s.value up) 1 out) :
    out = Side.rounded up :=
  ok.unique (nearest s up)

end JsProof.Objects.Intl.NumberLimits
