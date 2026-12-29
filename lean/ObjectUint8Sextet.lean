import ObjectUint8Text

/-!
RFC 4648 §§4–5. The finite inverse proof covers the entire digit and ASCII domains, then excludes every non-ASCII code unit using the outer guard. Padding is never an alphabet digit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4126

namespace JsProof.Objects.Uint8Text.Base64
open JsProof.Values

/-- Tables 1 and 2, indexed from zero. Inputs must be sextets. -/
def letter (url : Bool) (n : Nat) :=
  if n < 26 then 65+n
  else if n < 52 then 71+n
  else if n < 62 then n-4
  else if n = 62 then (if url then 45 else 43)
  else (if url then 95 else 47)

def digit (url : Bool) (u : Nat) : Option Nat :=
  if u < 128 then
    if 65 ≤ u ∧ u ≤ 90 then some (u-65)
    else if 97 ≤ u ∧ u ≤ 122 then some (u-71)
    else if 48 ≤ u ∧ u ≤ 57 then some (u+4)
    else if u = (if url then 45 else 43) then some 62
    else if u = (if url then 95 else 47) then some 63
    else none
  else none

private def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

private theorem each {f n} (ok : allBelow f n = true) (within : i < n) : f i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ within)
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at ok
    obtain ⟨last,init⟩ := ok
    exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ within)).elim (ih init) (fun e => e ▸ last)

variable {u n : Nat}

theorem letter_ok (url : Bool) (ok : n < 64) :
    digit url (letter url n) = some n ∧ letter url n < 128 ∧ letter url n ≠ 61 := by
  have all : allBelow (fun i => decide (digit url (letter url i) = some i ∧
      letter url i < 128 ∧ letter url i ≠ 61)) 64 = true := by cases url <;> rfl
  exact of_decide_eq_true (each all ok)

theorem inverse (url : Bool) (ok : n < 64) :
    digit url (letter url n) = some n := (letter_ok url ok).1

private def accepts (url : Bool) (c : Nat) : Bool :=
  match digit url c with
  | none => true
  | some i => decide (i < 64 ∧ c = letter url i)

theorem digit_iff : digit url u = some n ↔ n < 64 ∧ u = letter url n := by
  constructor
  · intro hit
    by_cases ascii : u < 128
    · have all : allBelow (accepts url) 128 = true := by cases url <;> rfl
      have ok := each all ascii
      rw [accepts,hit] at ok
      exact of_decide_eq_true ok
    · rw [digit,ite_eq_right ascii] at hit
      cases hit
  · rintro ⟨bound,rfl⟩
    exact inverse url bound

theorem unique (a : i < 64) (b : j < 64) (same : letter url i = letter url j) : i = j := by
  have dec := inverse url a
  rw [same,inverse url b] at dec
  exact (Option.some.inj dec).symm

end JsProof.Objects.Uint8Text.Base64
