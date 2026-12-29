import Test262UriUnits
import ObjectStringCaseLaws
import Test262Reflexivity

/-!
The encoding tests explicitly call toUpperCase. The Unicode default mapping fixes the percent sign and all sixteen uppercase hexadecimal digits in every context. The argument may contain any concatenation of these symbols.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriAscii
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape preserve hex)
open UriSurrogates (Make make_one decoder encoder indexed array)
open UriLiteral (Call)
open NumericSpaces (Steps)

open Strings.Casing (Direction Decoded Converted point_iff Direct)

def Fixed (u : Nat) := u < 128 ∧ Direction.upper.table.read u = [u]

def Stable (s : Text) := ∀ u ∈ s, Fixed u

def good (n : Nat) := decide (hex n < 128 ∧ Direction.upper.table.read (hex n) = [hex n])

theorem percent : Fixed 37 := ⟨by decide,by kernel_rfl⟩

theorem digits : NumericSpaces.checks good 0 16 = true := by kernel_rfl

theorem digit (lt : n < 16) : Fixed (hex n) :=
  by unfold Fixed; exact of_decide_eq_true ((NumericSpaces.checks_iff _ _ _).mp digits n (Nat.zero_le _) lt)

theorem escape_stable (lt : n < 256) : Stable (escape n) := by
  have h := digit ((Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr (show n < 16*16 from lt))
  have t := digit (Nat.mod_lt n (by decide : 0 < 16))
  intro u entry
  cases entry with
  | head => exact percent
  | tail _ next =>
    cases next with
    | head => exact h
    | tail _ remain =>
      cases remain with
      | head => exact t
      | tail _ impossible => cases impossible

theorem Stable.append (a : Stable s) (b : Stable t) : Stable (s ++ t) := by
  intro u hit
  cases List.mem_append.mp hit with
  | inl h => exact a u h
  | inr h => exact b u h

theorem Stable.valid (stable : Stable s) : Text.Valid s :=
  fun u member => Nat.lt_trans (stable u member).1 (by decide)

theorem Stable.decoded (stable : Stable s) : Decoded s s := by
  induction s with
  | nil => exact .done
  | cons u us ih =>
    have head := (stable u (.head _)).1
    have lo : u < 0xD800 := Nat.lt_trans head (by decide)
    exact .single (fun _ _ _ pair => Nat.not_lt_of_ge pair.1 lo)
      (ih (fun v member => stable v (.tail _ member)))

theorem Stable.upper (stable : Stable s) (before : List Nat) : Converted .upper before s s := by
  induction s generalizing before with
  | nil => exact .done
  | cons u us ih =>
    have mapped := (stable u (.head _)).2
    exact .next (point_iff.mp (show Strings.Casing.point .upper before u us = [u] from mapped))
      (ih (fun v member => stable v (.tail _ member)) (u::before))

theorem Stable.direct (stable : Stable s) (short : s.length ≤ 9007199254740991) :
    Direct .upper s s := by
  have units := Strings.Casing.decoded_roundtrip stable.valid
  rw [stable.decoded.exact] at units
  exact ⟨⟨stable.valid,short⟩,⟨s,s,stable.decoded,stable.upper [],units.symm⟩,stable.valid,short⟩

theorem byte_direct (small : n < 256) : Direct .upper (escape n) (escape n) :=
  (escape_stable small).direct (by exact (by decide : 3 ≤ 9007199254740991))

end JsProof.Test262.UriAscii
