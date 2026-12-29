import Test262GeneratorMetaSyntax
import Test262AnnexPropertyHeap
import Test262Source

/-!
ECMA-262 16th edition §12.9.4. Digit selection for one escaped decimal run at the end of a string. A leading 4–7 consumes at most two octal digits. A leading 8 or 9 produces its own character. Unconsumed decimal digits remain literal text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringLegacy
open Values (Text)
open GeneratorMeta (unpack repack)
open AnnexProperty (allowed permit)

abbrev Digits := List Nat

def peek : Digits → Option (Nat × Digits)
  | [] => none
  | n::ns => if n < 8 then some (n,ns) else none

theorem peek_iff : peek rest = some (n,more) ↔ rest = n::more ∧ n < 8 := by
  constructor
  · intro ok
    cases rest with
    | nil => cases ok
    | cons a as' =>
      rw [peek] at ok
      split at ok
      next oct => cases ok; exact ⟨rfl,oct⟩
      next => cases ok
  · rintro ⟨rfl,oct⟩
    rw [peek,ite_eq_left oct]

theorem no_oct : peek xs = none ↔ ∀ n rest, xs = n::rest → 8 ≤ n := by
  constructor
  · rintro no n rest rfl
    rw [peek] at no
    split at no
    next => cases no
    next bad => exact Nat.le_of_not_gt bad
  · intro no
    cases xs with
    | nil => rfl
    | cons n rest => rw [peek,ite_eq_right (Nat.not_lt_of_ge (no _ _ rfl))]

def choose (a : Nat) (tail : Digits) : Nat × Digits :=
  if a < 8 then
    match peek tail with
    | none => (a,tail)
    | some (b,rest) =>
      if a < 4 then
        match peek rest with
        | none => (8*a+b,rest)
        | some (c,more) => (64*a+8*b+c,more)
      else (8*a+b,rest)
  else (48+a,tail)

/-- The one-digit production also covers ordinary \0 when the very next
character is the closing quote. Strict legality is decided separately. -/
inductive Rule : Nat → Digits → Nat → Digits → Prop
  | decimal (high : 8 ≤ a) : Rule a rest (48+a) rest
  | one (oct : a < 8) (look : peek rest = none) : Rule a rest a rest
  | two (lo : a < 4) (oct : b < 8) (look : peek rest = none) :
      Rule a (b::rest) (8*a+b) rest
  | high (lo : 4 ≤ a) (hi : a < 8) (oct : b < 8) :
      Rule a (b::rest) (8*a+b) rest
  | three (lo : a < 4) (oct : b < 8) (last : c < 8) :
      Rule a (b::c::rest) (64*a+8*b+c) rest

theorem chosen (a : Nat) (tail : Digits) :
    Rule a tail (choose a tail).1 (choose a tail).2 := by
  rw [choose]
  split
  next oct =>
    cases second : peek tail with
    | none => exact .one oct second
    | some pair =>
      obtain ⟨b,rest⟩ := pair
      obtain ⟨rfl,ok⟩ := peek_iff.mp second
      dsimp only
      by_cases low : a < 4
      · cases third : peek rest with
        | none => rw [ite_eq_left low]; exact .two low ok third
        | some last =>
          obtain ⟨c,more⟩ := last
          obtain ⟨rfl,small⟩ := peek_iff.mp third
          rw [ite_eq_left low]
          exact .three low ok small
      · rw [ite_eq_right low]
        exact .high (Nat.le_of_not_gt low) oct ok
  next dec => exact .decimal (Nat.le_of_not_gt dec)

theorem Rule.selection (ok : Rule a tail unit rest) : choose a tail = (unit,rest) := by
  cases ok with
  | decimal high => rw [choose,ite_eq_right (Nat.not_lt_of_ge high)]
  | one oct look => rw [choose,ite_eq_left oct,look]
  | two low oct look =>
    rw [choose,ite_eq_left (Nat.lt_trans low (by decide : 4 < 8)),peek,
      ite_eq_left oct]
    dsimp only
    rw [look]
    exact ite_eq_left low
  | high low hi oct =>
    rw [choose,ite_eq_left hi,peek,ite_eq_left oct]
    exact ite_eq_right (Nat.not_lt_of_ge low)
  | three low oct last =>
    rw [choose,ite_eq_left (Nat.lt_trans low (by decide : 4 < 8)),peek,
      ite_eq_left oct]
    dsimp only
    rw [peek,ite_eq_left last]
    exact ite_eq_left low

theorem Rule.unique (a1 : Rule a ns x tail) (a2 : Rule a ns y more) :
    x = y ∧ tail = more :=
  Prod.mk.inj (a1.selection.symm.trans a2.selection)

theorem Rule.byte (ok : Rule a ns x rest) (digit : a < 10) : x < 256 := by
  cases ok with
  | decimal => exact Nat.lt_trans (Nat.add_lt_add_left digit 48) (by decide)
  | one oct => exact Nat.lt_trans oct (by decide)
  | two _ oct =>
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ digit))
      (Nat.le_of_lt_succ oct)) (by decide)
  | high _ hi oct =>
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ hi))
      (Nat.le_of_lt_succ oct)) (by decide)
  | three low oct last =>
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 64 (Nat.le_of_lt_succ low))
      (Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ oct))) (Nat.le_of_lt_succ last)) (by decide)

def digits (xs : Digits) := xs.all (fun d => decide (d < 10))

def unitString (unit : Nat) (more : Digits) : Text := unit::more.map (48+·)

def decode (strict : Bool) : Digits → Option Text
  | [] => none
  | a::tail => do
    guard (digits (a::tail))
    guard (strict = false ∨ a::tail = [0])
    let (unit,rest) := choose a tail
    pure (unitString unit rest)

inductive Decoded (strict : Bool) : Digits → Text → Prop
  | escaped (decimal : digits (a::tail) = true) (legal : strict = false ∨ a::tail = [0])
      (rule : Rule a tail unit rest) : Decoded strict (a::tail) (unitString unit rest)

theorem decode_iff : decode strict ns = some s ↔ Decoded strict ns s := by
  constructor
  · intro ok
    cases ns with
    | nil => cases ok
    | cons a tail =>
      obtain ⟨_,valid,ok⟩ := unpack ok
      obtain ⟨_,legal,ok⟩ := unpack ok
      have rule := chosen a tail
      cases result : choose a tail with
      | mk unit rest =>
        rw [result] at rule ok
        cases ok
        exact .escaped (allowed valid) (allowed legal) rule
  · intro ok
    cases ok with
    | escaped dec legal rule =>
      rw [decode,rule.selection]
      exact repack (permit dec) (repack (permit legal) rfl)

theorem strict_iff : decode true ns = some s ↔ ns = [0] ∧ s = [0] := by
  constructor
  · intro ok
    cases decode_iff.mp ok with
    | escaped _ legal _ =>
      have only := legal.resolve_left (by decide)
      rw [only] at ok ⊢
      exact ⟨rfl,(Option.some.inj ok).symm⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem digits_tail (input : digits (a::ns) = true) : digits ns = true := by
  rw [digits,List.all_cons,Bool.and_eq_true] at input
  exact input.2

theorem Rule.remaining (rule : Rule a ns x rest) (ok : digits ns = true) :
    digits rest = true := by
  cases rule with
  | one | decimal => exact ok
  | two | high => exact digits_tail ok
  | three => exact digits_tail (digits_tail ok)

theorem ascii_tail (ok : digits rest = true) : Text.Valid (rest.map (48+·)) := by
  induction rest with
  | nil => exact fun _ bad => nomatch bad
  | cons c cs ih =>
    have smaller := ih (digits_tail ok)
    rw [digits,List.all_cons,Bool.and_eq_true] at ok
    have small : c < 10 := of_decide_eq_true ok.1
    intro u mem
    cases mem with
    | head => exact Nat.lt_trans (Nat.add_lt_add_left small 48) (by decide)
    | tail _ left => exact smaller _ left

theorem Decoded.valid (ok : Decoded strict ns s) : Text.Valid s := by
  cases ok with
  | escaped all _ rule =>
    have later := ascii_tail (rule.remaining (digits_tail all))
    rw [digits,List.all_cons,Bool.and_eq_true] at all
    intro u mem
    cases mem with
    | head => exact Nat.lt_trans (rule.byte (of_decide_eq_true all.1)) (by decide)
    | tail _ rest => exact later _ rest

end JsProof.Test262.StringLegacy
