import Test262UriCodec

/-!
ECMA-262 2025 §19.2.6.5 and RFC 3629 §3. Assemble each byte from a fixed tag and the relevant six-bit groups of a scalar value. The decoder consumes each extra group with its original remainder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriEncode
open JsProof.Values
open UriCodec (Mode escape preserve octet_escape Pull Decodes prepend)

def word (cp : Nat) := decide (65 ≤ cp ∧ cp ≤ 90 ∨ 97 ≤ cp ∧ cp ≤ 122 ∨
    48 ≤ cp ∧ cp ≤ 57 ∨ cp = 95)

def always (cp : Nat) := word cp || ([45,46,33,126,42,39,40,41] : Text).contains cp
def plain (m : Mode) (cp : Nat) := decide (cp < 128) && (preserve m cp || always cp)

theorem plain_small (yes : plain m cp = true) : cp < 128 :=
  by rw [plain,Bool.and_eq_true,decide_eq_true_eq] at yes;exact yes.1

theorem plain_ne (yes : plain m cp = true) : cp ≠ 37 := by
  intro eq;subst cp;cases m <;> cases yes

theorem escaped_not_preserved (small : cp < 128) (no : plain m cp = false) :
    preserve m cp = false := by
  cases eq : preserve m cp with
  | false => rfl
  | true =>
    rw [plain,eq,decide_eq_true small] at no
    cases no

def cont (cp : Nat) := 128 + cp%64
def trail (cp : Nat) := escape (cont cp)
def two (cp : Nat) := escape (192+cp/64) ++ trail cp
def three (cp : Nat) := escape (224+cp/64/64) ++ (trail (cp/64) ++ trail cp)
def four (cp : Nat) := escape (240+cp/64/64/64) ++ (trail (cp/64/64) ++ (trail (cp/64) ++ trail cp))

/-- Scalar inputs use exactly one of the shortest UTF-8 sequences. -/
def print (cp : Nat) :=
  if cp < 128 then escape cp else
  if cp < 2048 then two cp else
  if cp < 65536 then three cp else four cp

def scalar (cp : Nat) := cp < 0x110000 ∧ (cp < 0xD800 ∨ 0xE000 ≤ cp)

inductive Spelled (cp : Nat) : Text → Prop where
  | ascii (small : cp < 128) : Spelled cp (escape cp)
  | twoOctets (lower : 128 ≤ cp) (upper : cp < 2048) : Spelled cp (two cp)
  | threeOctets (lower : 2048 ≤ cp) (upper : cp < 65536)
    (notSurrogate : cp < 0xD800 ∨ 0xE000 ≤ cp) : Spelled cp (three cp)
  | fourOctets (lower : 65536 ≤ cp) (upper : cp < 0x110000) : Spelled cp (four cp)

theorem spelled (valid : scalar cp) : Spelled cp (print cp) := by
  rw [print]
  split
  next h => exact .ascii h
  next h =>
    split
    next t => exact .twoOctets (Nat.le_of_not_lt h) t
    next t =>
      split
      next u => exact .threeOctets (Nat.le_of_not_lt t) u valid.2
      next u => exact .fourOctets (Nat.le_of_not_lt u) valid.1

theorem Spelled.output (ok : Spelled cp s) : print cp = s := by
  rw [print]
  cases ok with
  | ascii small => rw [ite_eq_left small]
  | twoOctets lo hi => rw [ite_eq_right (Nat.not_lt_of_ge lo),ite_eq_left hi]
  | threeOctets lo hi _ =>
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 128 ≤ 2048) lo)),
      ite_eq_right (Nat.not_lt_of_ge lo),ite_eq_left hi]
  | fourOctets lo hi =>
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 128 ≤ 65536) lo)),
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (by decide : 2048 ≤ 65536) lo)),
      ite_eq_right (Nat.not_lt_of_ge lo)]

theorem Spelled.valid (ok : Spelled cp s) : scalar cp := by
  cases ok with
  | ascii small =>
    exact ⟨Nat.lt_trans small (by decide),.inl (Nat.lt_trans small (by decide))⟩
  | twoOctets _ hi =>
    exact ⟨Nat.lt_trans hi (by decide),.inl (Nat.lt_trans hi (by decide))⟩
  | threeOctets _ hi outside => exact ⟨Nat.lt_trans hi (by decide),outside⟩
  | fourOctets lo hi => exact ⟨hi,.inr (Nat.le_trans (by decide) lo)⟩

theorem spelling_iff : Spelled cp s ↔ scalar cp ∧ print cp = s := by
  refine ⟨fun ok => ⟨ok.valid,ok.output⟩,?_⟩
  rintro ⟨h,rfl⟩;exact spelled h

theorem cont_range (cp : Nat) : 128 ≤ cont cp ∧ cont cp < 192 :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt cp (by decide : 0 < 64)) 128⟩

theorem more (read : Pull n v s cp rest) : Pull (n+1) (v/64) (trail v ++ s) cp rest := by
  have good := cont_range v
  refine .next (octet_escape (Nat.lt_trans good.2 (by decide))) good ?_
  rw [cont,Nat.add_sub_cancel_left,Nat.div_add_mod']
  exact read

end JsProof.Test262.UriEncode
