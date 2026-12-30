import ObjectIntlRoundLayout

/-!
ECMA-402 PartitionNumberPattern for decimal style, decimal notation,
and no visible grouping. The four BMP digit alphabets are exactly the
entries in the pinned testIntl.js numberingSystemDigits table. Static
parts, including direction marks and signs, may vary across locales.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Values (Text)

inductive Alphabet where
  | arab | latn | thai | hanidec
  deriving Repr, DecidableEq, Lean.ToExpr

def Alphabet.table : Alphabet → Text
  | .arab => [1632,1633,1634,1635,1636,1637,1638,1639,1640,1641]
  | .latn => [48,49,50,51,52,53,54,55,56,57]
  | .thai => [3664,3665,3666,3667,3668,3669,3670,3671,3672,3673]
  | .hanidec => [12295,19968,20108,19977,22235,20116,20845,19971,20843,20061]

def Alphabet.label : Alphabet → String
  | .arab => "arab"
  | .latn => "latn"
  | .thai => "thai"
  | .hanidec => "hanidec"

def glyphAt : Nat → Text → Nat
  | 0,x::_ => x
  | i+1,_::xs => glyphAt i xs
  | _,[] => 0

def Alphabet.glyph (a : Alphabet) (c : Nat) := glyphAt (c-48) a.table
def Alphabet.known (a : Alphabet) (d : Nat) := a.table.any (fun c => decide (c=d))
def Alphabet.localize (a : Alphabet) (s : Text) := s.map a.glyph

theorem Alphabet.matches (a : Alphabet) {c : Nat} (_lo : 48 ≤ c) (hi : c ≤ 57) :
    a.known (a.glyph c) = true := by
  have h : ∀ (xs : Text) (i : Nat), i < xs.length →
      xs.any (fun d => decide (d = glyphAt i xs)) = true := by
    intro xs
    induction xs with
    | nil => exact fun _ bad => (Nat.not_lt_zero _ bad).elim
    | cons x xs ih =>
      intro i small
      rw [List.any_cons,Bool.or_eq_true]
      cases i with
      | zero => exact .inl (decide_eq_true rfl)
      | succ i => exact .inr (ih i (Nat.lt_of_succ_lt_succ small))
  have width : a.table.length = 10 := by cases a <;> rfl
  exact h a.table (c-48) (by rw [width];exact Nat.succ_le_succ (Nat.sub_le_sub_right hi 48))

structure Affix where
  left : Text
  separator : Text
  right : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Static (a : Alphabet) (s : Text) := ∀ c ∈ s, a.known c = false

structure Eligible (a : Alphabet) (f : Affix) : Prop where
  left : Static a f.left
  sep : Static a f.separator
  nonempty : f.separator ≠ []
  right : Static a f.right

def localized (a : Alphabet) (f : Affix) (b : Body) :=
  f.left ++ (a.localize b.whole ++
    (if b.fraction = [] then f.right else f.separator ++ (a.localize b.fraction ++ f.right)))

end JsProof.Objects.Intl.Round
