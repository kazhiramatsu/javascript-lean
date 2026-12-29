import Test262NumericPrefixDecimal
import Test262DynamicUnaryOperand

/-!
ECMA-262 §19.2.5. The digit alphabet extends to both cases of Z. The
accepted part has a positional value, ends before the first invalid unit
and is at least as long as every other all-digit prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values

open NumericText (Digits space sign)

def digit36 (r u : Nat) : Option Nat :=
  let n := if 48 ≤ u ∧ u ≤ 57 then u-48
    else if 65 ≤ u ∧ u ≤ 90 then u-55
    else if 97 ≤ u ∧ u ≤ 122 then u-87
    else r
  if n < r then some n else none

theorem digit36_lt (yes : digit36 r u = some n) : n < r := by
  have good : ∀ m, (if m < r then some m else none) = some n → n < r := by
    intro m eq
    split at eq
    next lt => cases eq; exact lt
    next => cases eq
  exact good _ yes

def digits (r v k : Nat) : Text → Digits
  | [] => ⟨v,k,[]⟩
  | u :: us => match digit36 r u with
    | none => ⟨v,k,u :: us⟩
    | some n => digits r (v*r+n) (k+1) us

inductive Reads (r : Nat) : Nat → Nat → Text → Digits → Prop where
  | nil (v k) : Reads r v k [] ⟨v,k,[]⟩
  | stop {v k u us} (bad : digit36 r u = none) : Reads r v k (u::us) ⟨v,k,u::us⟩
  | step {v k u us n d} (good : digit36 r u = some n)
      (rest : Reads r (v*r+n) (k+1) us d) : Reads r v k (u::us) d

theorem reads_digits (r v k : Nat) (s : Text) : Reads r v k s (digits r v k s) := by
  induction s generalizing v k with
  | nil => exact .nil _ _
  | cons u us ih =>
    rw [digits]
    cases ok : digit36 r u with
    | none => exact .stop ok
    | some n => exact .step ok (ih _ _)

theorem Reads.eq (ok : Reads r v k s d) : digits r v k s = d := by
  induction ok with
  | nil => rfl
  | stop bad => rw [digits,bad]
  | step good _ ih => rw [digits,good];exact ih

theorem digits_iff : digits r v k s = d ↔ Reads r v k s d :=
  ⟨fun e => e ▸ reads_digits _ _ _ _,Reads.eq⟩

inductive Magnitude (r : Nat) : Nat → Text → Nat → Prop where
  | nil (v) : Magnitude r v [] v
  | step {v u us n x} (good : digit36 r u = some n) (tail : Magnitude r (v*r+n) us x) :
      Magnitude r v (u::us) x

theorem Reads.exact (h : Reads r v k s d) :
    ∃ z, s = z ++ d.rest ∧ k + z.length = d.count ∧ Magnitude r v z d.value := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,.nil _⟩
  | stop => exact ⟨[],rfl,rfl,.nil _⟩
  | @step v k u us n d good rest ih =>
    obtain ⟨z,eq,len,ok⟩ := ih
    refine ⟨u::z,?_,?_,.step good ok⟩
    · rw [eq,List.cons_append]
    · rw [List.length_cons,Nat.add_comm z.length,← Nat.add_assoc,len]

theorem Reads.stopped (h : Reads r v k s d) :
    ∀ u t, d.rest = u::t → digit36 r u = none := by
  induction h with
  | nil => intro _ _ eq;cases eq
  | stop bad => intro _ _ eq;cases eq;exact bad
  | step _ _ ih => exact ih

theorem Reads.maximal (h : Reads r v k s d) (eq : s = z ++ tail) (valid : Magnitude r v z x) :
    k + z.length ≤ d.count := by
  induction valid generalizing k s with
  | nil =>
    obtain ⟨w,_,len,_⟩ := h.exact
    rw [← len]
    exact Nat.le_add_right _ _
  | @step v u us n x good _ ih =>
    rw [eq,List.cons_append] at h
    cases h with
    | stop bad => cases good.symm.trans bad
    | @step _ _ _ _ m _ yes rest =>
      cases Option.some.inj (yes.symm.trans good)
      rw [List.length_cons,Nat.add_comm us.length,← Nat.add_assoc]
      exact ih rest rfl

def choose (r : Int) (s : Text) : Option (Nat × Text) := do
  guard (r = 0 ∨ 2 ≤ r ∧ r ≤ 36)
  if r = 0 ∨ r = 16 then
    match s with
    | 48 :: 88 :: after | 48 :: 120 :: after => return (16,after)
    | _ => pure ()
  return (if r = 0 then 10 else r.toNat,s)

theorem invalid_base (h : r ≠ 0) (bad : ¬ (2 ≤ r ∧ r ≤ 36)) :
    choose r t = none := by
  unfold choose
  have no : ¬(r = 0 ∨ 2 ≤ r ∧ r ≤ 36) := fun ok => ok.elim h bad
  rw [show (guard (r = 0 ∨ 2 ≤ r ∧ r ≤ 36) : Option Unit) = none from ite_eq_right no]
  rfl

theorem default_base {s : Text} :
    choose 0 (48::120::s) = some (16,s) ∧ choose 0 (48::88::s) = some (16,s) ∧
    choose 16 (48::120::s) = some (16,s) ∧ choose 16 (48::88::s) = some (16,s) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem explicit_base (b : 2 ≤ r ∧ r ≤ 36) (nz : r ≠ 0) (other : r ≠ 16) :
    choose r s = some (r.toNat,s) := by
  unfold choose
  rw [ite_eq_right (show ¬(r = 0 ∨ r = 16) from fun e => e.elim nz other),ite_eq_right nz]
  rw [show (guard (r = 0 ∨ 2 ≤ r ∧ r ≤ 36) : Option Unit) = some () from
    ite_eq_left (Or.inr b)]
  rfl

end JsProof.Test262.NumericPrefix
