import Test262NumericTextRules

/-!
ECMA-262 Edition 16 §19.2.6. ParseHexOctet accepts either hex case. The byte formatter uses uppercase and preserves leading zeroes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriCodec
open JsProof.Values

inductive Mode where
  | uri | component
  deriving Repr,DecidableEq,Lean.ToExpr

/-- The RFC 2396 set used by Edition 16, including the number sign. -/
def reserved : Text := [59,47,63,58,64,38,61,43,36,44,35]
def preserve : Mode → Nat → Bool
  | .uri,u => reserved.contains u
  | .component,_ => false

def hex (n : Nat) := if n < 10 then n+48 else n+55
def escape (n : Nat) : Text := [37,hex (n / 16),hex (n % 16)]

def octet (a b : Nat) : Option Nat := do
  let high ← NumericText.digit 16 a
  let low ← NumericText.digit 16 b
  return high*16+low

theorem octet_iff : octet a b = some u ↔
    ∃ h l, NumericText.digit 16 a = some h ∧ NumericText.digit 16 b = some l ∧ u = h*16+l := by
  rw [octet]
  constructor
  · intro hit
    cases x : NumericText.digit 16 a with
    | none => rw [x] at hit; cases hit
    | some h =>
      cases y : NumericText.digit 16 b with
      | none => rw [x,y] at hit; cases hit
      | some l =>
        rw [x,y] at hit
        exact ⟨_,_,rfl,rfl,(Option.some.inj hit).symm⟩
  · rintro ⟨h,l,x,y,rfl⟩
    rw [x,y]
    rfl

theorem missing (bad : NumericText.digit 16 a = none ∨ NumericText.digit 16 b = none) :
    octet a b = none := by
  cases ok : octet a b with
  | none => rfl
  | some v =>
    obtain ⟨_,_,x,y,_⟩ := octet_iff.mp ok
    cases bad with
    | inl h => cases h.symm.trans x
    | inr h => cases h.symm.trans y

theorem digit_lt (hit : NumericText.digit base a = some h) : h < base := by
  have test : ∀ n, (if n < base then some n else none) = some h → h < base := by
    intro n ok
    split at ok
    next yes => cases ok; exact yes
    next => cases ok
  exact test _ hit

theorem octet_lt (hit : octet a b = some u) : u < 256 := by
  obtain ⟨h,l,x,y,rfl⟩ := octet_iff.mp hit
  exact Nat.lt_of_le_of_lt (Nat.add_le_add
    (Nat.mul_le_mul_right 16 (Nat.le_of_lt_succ (digit_lt x) : h ≤ 15))
    (Nat.le_of_lt_succ (digit_lt y) : l ≤ 15)) (by decide)

theorem hex_iff (bounded : n < 16) : NumericText.digit 16 (hex n) = some n := by
  rw [hex]
  split
  next small =>
    have lo : 48 ≤ n+48 := Nat.le_add_left _ _
    have hi : n+48 ≤ 57 := Nat.add_le_add_right (Nat.le_of_lt_succ small : n ≤ 9) _
    rw [NumericText.digit,ite_eq_left (And.intro lo hi)]
    rw [Nat.add_sub_cancel,ite_eq_left bounded]
  next big =>
    have lo : 65 ≤ n+55 := Nat.add_le_add_right (Nat.le_of_not_lt big) 55
    have hi : n+55 ≤ 70 := Nat.add_le_add_right (Nat.le_of_lt_succ bounded : n ≤ 15) _
    have no : ¬ (48 ≤ n+55 ∧ n+55 ≤ 57) :=
      fun h => Nat.not_lt_of_ge (Nat.le_trans lo h.2) (by decide)
    rw [NumericText.digit,ite_eq_right no,ite_eq_left (And.intro lo hi)]
    rw [Nat.add_sub_cancel,ite_eq_left bounded]

theorem octet_escape (bounded : n < 256) :
    octet (hex (n/16)) (hex (n%16)) = some n := by
  have hi : n/16 < 16 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr bounded
  exact octet_iff.mpr ⟨_,_,hex_iff hi,hex_iff (Nat.mod_lt n (by decide : 0 < 16)),
    (Nat.div_add_mod' n 16).symm⟩

end JsProof.Test262.UriCodec
