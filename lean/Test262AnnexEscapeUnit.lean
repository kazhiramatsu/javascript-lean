import Test262UriCodecOctet

/-!
ECMA-262 2025 B.2.1.1 and B.2.1.2. All operations consume UTF-16 code units, including lone surrogates. Reuse only the hexadecimal formatter and parser from the URI functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscape
open JsProof.Values (Text)
open UriCodec (hex octet octet_escape octet_lt)

def plain (u : Nat) :=
  decide (65 ≤ u ∧ u ≤ 90) || decide (97 ≤ u ∧ u ≤ 122) ||
  decide (48 ≤ u ∧ u ≤ 57) || decide (u = 95 ∨ u = 64 ∨ u = 42 ∨ u = 43 ∨ u = 45 ∨ u = 46 ∨ u = 47)

def digits (n : Nat) := [hex (n/16),hex (n%16)]

def emit (u : Nat) : Text :=
  if plain u then [u] else
  if u < 256 then 37 :: digits u
  else 37 :: 117 :: digits (u/256) ++ digits (u%256)

def escape : Text → Text
  | [] => []
  | u::tail => emit u ++ escape tail

def four (a b c d : Nat) : Option Nat := do
  let high ← octet a b
  let low ← octet c d
  pure (high * 256 + low)

theorem four_iff {a b c d u} : four a b c d = some u ↔
    ∃ h l, octet a b = some h ∧ octet c d = some l ∧ u = h * 256 + l := by
  rw [four]
  constructor
  · intro ok
    cases high : octet a b with
    | none => rw [high] at ok;cases ok
    | some h =>
      cases low : octet c d with
      | none => rw [high,low] at ok;cases ok
      | some l =>
        rw [high,low] at ok
        exact ⟨h,l,rfl,rfl,(Option.some.inj ok).symm⟩
  · rintro ⟨h,l,a,b,rfl⟩
    rw [a,b]
    rfl

theorem four_lt {a b c d u} (hit : four a b c d = some u) : u < 65536 := by
  obtain ⟨hi,lo,h,l,rfl⟩ := four_iff.mp hit
  have x : hi ≤ 255 := Nat.le_of_lt_succ (octet_lt h)
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right 256 x) (octet_lt l)

theorem four_hex {u : Nat} (bound : u < 65536) :
    four (hex (u / 256 / 16)) (hex (u / 256 % 16))
      (hex (u % 256 / 16)) (hex (u % 256 % 16)) = some u :=
  four_iff.mpr ⟨_,_,octet_escape ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr bound),
    octet_escape (Nat.mod_lt _ (by decide : 0 < 256)),(Nat.div_add_mod' u 256).symm⟩

def tail4 : Text → Option (Nat × Text)
  | a::b::c::d::rest => (four a b c d).map (·,rest)
  | _ => none

def tail2 (a : Nat) : Text → Option (Nat × Text)
  | b::rest => (octet a b).map (·,rest)
  | [] => none

/-- A short prefix beginning with lowercase u cannot be two hex digits.
The ordinary two-digit fallback would therefore fail as well. -/
def marker : Text → Option (Nat × Text)
  | [] => none
  | a::rest => if a = 117 then tail4 rest else tail2 a rest

theorem short_u (rest : Text) : tail2 117 rest = none := by
  cases rest <;> rfl

def step (u : Nat) (xs : Text) :=
  if u = 37 then (marker xs).getD (u,xs) else (u,xs)

theorem copied {u : Nat} (notPct : u ≠ 37) (xs : Text) : step u xs = (u,xs) := by
  rw [step,ite_eq_right notPct]

theorem malformed {xs : Text} (none : marker xs = Option.none) :
    step 37 xs = (37,xs) := by
  rw [step,ite_eq_left rfl,none]
  rfl

theorem short {a b u : Nat} (hit : octet a b = some u) (xs : Text) :
    step 37 (a::b::xs) = (u,xs) := by
  have ne : a ≠ 117 := by
    intro bad
    subst a
    cases hit
  rw [step,ite_eq_left rfl,marker,ite_eq_right ne,tail2,hit]
  rfl

theorem long {a b c d u : Nat} (hit : four a b c d = some u) (xs : Text) :
    step 37 (117::a::b::c::d::xs) = (u,xs) := by
  rw [step,ite_eq_left rfl,marker,ite_eq_left rfl,tail4,hit]
  rfl

end JsProof.Test262.AnnexEscape
