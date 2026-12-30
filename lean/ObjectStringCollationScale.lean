import ObjectStringCollation
import NumberOrder

/-! ECMA-402 CompareStrings orders its inputs. A fixed numeric
scale across distinct Collator creations is a separate host premise.
Represent the three observed outcomes without fixing the locale
or the relative order of two distinct strings. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Strings.Collation.Scale
open Values (Number Text)

def unit : Ordering → Number
  | .lt => .ofInt (-1)
  | .eq => .posZero
  | .gt => .ofNat 1

def opposite : Ordering → Ordering
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

theorem same (s : Ordering) : (unit s).strictEqual (unit s) = true := by
  cases s <;> rfl

theorem reversed (s : Ordering) :
    (unit s).strictEqual (unit (opposite s)).negate = true := by
  cases s <;> rfl

abbrev Stream := Nat → Collator

/-- A common sign and unit scale on a particular pair. Other arguments
and other creation sites remain unrestricted. -/
def At (calls : Stream) (index : Nat) (x y : Text) (s : Ordering) :=
  (calls index).compare x y = unit s

def stretch (n : Number) := if n = unit .gt then Number.ofNat 2 else n

theorem preserves (n : Number) :
    (stretch n).lt .posZero = n.lt .posZero ∧
    (stretch n).gt .posZero = n.gt .posZero ∧
    (stretch n).strictEqual (.ofNat 0) = n.strictEqual (.ofNat 0) ∧
    (stretch n).isNaN = n.isNaN := by
  unfold stretch
  split
  next yes => subst n;exact ⟨rfl,rfl,rfl,rfl⟩
  next => exact ⟨rfl,rfl,rfl,rfl⟩

def scaled (c : Collator) : Collator where
  compare x y := stretch (c.compare x y)
  reflexive x := (preserves _).2.2.1.trans (c.reflexive x)
  canonical x y d ne left right := by
    rw [c.canonical x y d ne left right]
    rfl

/-- The positive side may increase in magnitude without changing
the signs of any pair or affecting zero or NaN. -/
theorem magnitude_matters {c : Collator} {x y : Text}
    (a : c.compare x y = unit .lt) (b : c.compare y x = unit .gt) :
    ((scaled c).compare x y).strictEqual ((scaled c).compare y x).negate = false ∧
    (c.compare y x).strictEqual ((scaled c).compare y x) = false := by
  change (stretch (c.compare x y)).strictEqual (stretch (c.compare y x)).negate = false ∧
    (c.compare y x).strictEqual (stretch (c.compare y x)) = false
  rw [a,b]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.Strings.Collation.Scale
