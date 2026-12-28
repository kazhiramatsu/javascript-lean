import ObjectRegExpUnicode

/-! Single-character classes in Unicode mode. Unicode 17 CaseFolding.txt
contains S (simple) entries for U+1FD3, U+1FE3 and U+FB05. Their full
mappings contain multiple code points and are inapplicable here.
The supported folded classes are the complete inverse images of
U+0390, U+03B0 and U+FB06 under the simple/common mapping. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPoint
open RegExpCore (Class)

inductive Pair where
  | iota | upsilon | ligature
  deriving Repr, DecidableEq, Lean.ToExpr

def Pair.origin : Pair → Nat
  | .iota => 0x1FD3
  | .upsilon => 0x1FE3
  | .ligature => 0xFB05

def Pair.target : Pair → Nat
  | .iota => 0x0390
  | .upsilon => 0x03B0
  | .ligature => 0xFB06

def pair : Nat → Option Pair
  | 0x1FD3 | 0x0390 => some .iota
  | 0x1FE3 | 0x03B0 => some .upsilon
  | 0xFB05 | 0xFB06 => some .ligature
  | _ => none

-- Only mappings into the three target code points are needed.
def Pair.project (p : Pair) (c : Nat) := if c = p.origin then p.target else c

def Pair.members (p : Pair) : Class :=
  ⟨[.atom (.literal p.origin),.atom (.literal p.target)],false⟩

theorem inverse (p : Pair) (c : Nat) :
    p.members.accepts false c = true ↔ p.project c = p.target := by
  change ((decide (c = p.origin) || false) || ((decide (c = p.target) || false) || false)) = true ↔ _
  rw [Bool.or_false,Bool.or_false,Bool.or_false]
  rw [Pair.project]
  split
  next eq => rw [decide_eq_true eq];exact ⟨fun _ => rfl,fun _ => rfl⟩
  next no =>
    rw [decide_eq_false no,Bool.false_or]
    exact decide_eq_true_iff

theorem image (selected : pair u = some p) : p.project u = p.target := by
  unfold pair at selected
  split at selected <;> cases selected <;> rfl

theorem equal_images (selected : pair u = some p) :
    p.members.accepts false c = true ↔ p.project c = p.project u := by
  rw [image selected,inverse]

theorem closed (p : Pair) :
    pair p.origin = some p ∧ pair p.target = some p ∧ p.origin ≠ p.target := by
  cases p <;> decide

def single (lo hi : Nat) : Class := ⟨[.range lo hi],false⟩

theorem interval (lo hi c : Nat) : (single lo hi).accepts false c = true ↔ lo ≤ c ∧ c ≤ hi := by
  change ((decide (lo ≤ c ∧ c ≤ hi) || false) || false) = true ↔ _
  rw [Bool.or_false,Bool.or_false,decide_eq_true_iff]

end JsProof.Objects.RegExpPoint
