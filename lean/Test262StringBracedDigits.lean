import TextValue

/-! ECMA-262 §§12.9.4 and 12.9.6. HexDigits must be nonempty. The
mathematical value is bounded at the end, without machine truncation.
This rule applies to both quoted and regexp code point escapes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringBraced

def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def number (a : Nat) : List Char → Option Nat
  | [] => some a
  | c :: cs => do number (a * 16 + (← digit c)) cs

inductive Digits : Nat → List Char → Nat → Prop where
  | done : Digits n [] n
  | more : digit c = some d → Digits (a * 16 + d) cs n → Digits a (c :: cs) n

theorem Digits.exact (h : Digits a cs n) : number a cs = some n := by
  induction h with
  | done => rfl
  | more first _ ih => rw [number,first]; exact ih

theorem digits_iff : number a cs = some n ↔ Digits a cs n := by
  refine ⟨?_,Digits.exact⟩
  induction cs generalizing a with
  | nil =>
    intro h
    cases h
    exact .done
  | cons c cs ih =>
    intro h
    cases hd : digit c with
    | none => rw [number,hd] at h; cases h
    | some d =>
      rw [number,hd] at h
      exact .more hd (ih h)

def point (cs : List Char) : Option Nat := do
  if cs.isEmpty then none else
    let n ← number 0 cs
    if n ≤ 0x10ffff then some n else none

def CodePoint (cs : List Char) (n : Nat) :=
  cs ≠ [] ∧ Digits 0 cs n ∧ n ≤ 0x10ffff

theorem codePoint_iff : point cs = some n ↔ CodePoint cs n := by
  cases cs with
  | nil => exact ⟨(by intro h; cases h),fun h => False.elim (h.1 rfl)⟩
  | cons c cs =>
    constructor
    · intro h
      unfold point at h
      cases hd : number 0 (c :: cs) with
      | none => rw [hd] at h; cases h
      | some v =>
        rw [hd] at h
        change (if v ≤ 0x10ffff then some v else none) = some n at h
        split at h
        next small =>
          cases h
          exact ⟨List.cons_ne_nil _ _,digits_iff.mp hd,small⟩
        next => cases h
    · intro h
      rw [point,h.2.1.exact]
      exact ite_eq_left h.2.2

def padded (n : Nat) (cs : List Char) : List Char :=
  List.replicate n '0' ++ cs

theorem digits_zeroes (n : Nat) (cs : List Char) :
    number 0 (padded n cs) = number 0 cs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [padded,List.replicate_succ,List.cons_append]
    exact ih

theorem point_zeroes (n : Nat) (nonempty : cs ≠ []) :
    point (padded n cs) = point cs := by
  cases cs with
  | nil => exact False.elim (nonempty rfl)
  | cons c cs =>
    have someDigits : (padded n (c :: cs)).isEmpty = false := by
      cases n with
      | zero => rfl
      | succ n => rw [padded,List.replicate_succ];rfl
    unfold point
    rw [someDigits,digits_zeroes]
    rfl

theorem leading_zeroes (n : Nat) (h : CodePoint cs cp) : CodePoint (padded n cs) cp :=
  codePoint_iff.mp ((point_zeroes n h.1).trans (codePoint_iff.mpr h))

end JsProof.Test262.StringBraced
