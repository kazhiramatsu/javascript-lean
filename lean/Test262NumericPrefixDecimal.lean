import Test262NumericTextRules
import Test262Reflexivity

/-!
ECMA-262 §19.2.4. Existence and uniqueness of the maximal decimal prefix
follow from the grammar alone. Unsupported rounding cannot select a shorter
prefix or turn into NaN. The numeric grammar uses only ASCII units.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values

open NumericText (Literal decimal evaluate space)

-- Longest prefix of StrDecimalLiteral, with no rounding attempt until
-- the lexical choice is final. An incomplete exponent can roll back.
def longest (s : Text) : Nat → Option Literal
  | 0 => none
  | n+1 => match decimal (s.take (n+1)) with
    | some d => some d
    | none => longest s n

def Longest (s : Text) (n : Nat) : Option Literal → Prop
  | none => ∀ m, m ≤ n → decimal (s.take m) = none
  | some d => ∃ m, m ≤ n ∧ decimal (s.take m) = some d ∧
      ∀ k, m < k → k ≤ n → decimal (s.take k) = none

theorem zero (s : Text) : decimal (s.take 0) = none := rfl

theorem maximal (s : Text) (n : Nat) : Longest s n (longest s n) := by
  induction n with
  | zero =>
    rw [longest,Longest]
    intro m bound
    rw [Nat.eq_zero_of_le_zero bound]
    exact zero s
  | succ n ih =>
    rw [longest]
    cases step : decimal (s.take (n+1)) with
    | some d =>
      exact ⟨n+1,Nat.le_refl _,step,fun k gt le => False.elim (Nat.not_lt_of_ge le gt)⟩
    | none =>
      cases prev : longest s n with
      | some d =>
        rw [prev,Longest] at ih
        obtain ⟨m,lim,prefixOK,after⟩ := ih
        refine ⟨m,Nat.le_succ_of_le lim,prefixOK,?_⟩
        intro k gt le
        cases Nat.eq_or_lt_of_le le with
        | inl eq => rw [eq]; exact step
        | inr lt => exact after k gt (Nat.le_of_lt_succ lt)
      | none =>
        rw [prev,Longest] at ih
        intro k le
        cases Nat.eq_or_lt_of_le le with
        | inl eq => rw [eq]; exact step
        | inr lt => exact ih k (Nat.le_of_lt_succ lt)

theorem longest_unique (h : Longest s n a) (g : Longest s n b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      obtain ⟨k,le,yes,_⟩ := g
      cases yes.symm.trans (h k le)
  | some x =>
    obtain ⟨m,lm,yx,ax⟩ := h
    cases b with
    | none => cases yx.symm.trans (g m lm)
    | some y =>
      obtain ⟨k,lk,yy,ay⟩ := g
      cases Nat.lt_trichotomy m k with
      | inl lt => cases yy.symm.trans (ax k lt lk)
      | inr rest =>
        cases rest with
        | inl eq => cases eq; exact yx.symm.trans yy
        | inr lt => cases yx.symm.trans (ay m lt lm)

theorem longest_iff : longest s n = d ↔ Longest s n d :=
  ⟨fun e => e ▸ maximal s n, fun h => longest_unique (maximal s n) h⟩

def parseFloat (s : Text) : Option Number :=
  let t := s.dropWhile space
  if t.length ≤ 1024 then evaluate (longest t t.length) else none

def Floating (s : Text) (x : Number) : Prop :=
  let t := s.dropWhile space
  t.length ≤ 1024 ∧ ∃ d, Longest t t.length d ∧ NumericText.Value d x

theorem parseFloat_iff : parseFloat s = some x ↔ Floating s x := by
  unfold Floating parseFloat
  dsimp only
  split
  next bound =>
    rw [NumericText.evaluate_iff]
    refine ⟨fun ok => ⟨bound,_,maximal _ _,ok⟩,?_⟩
    rintro ⟨_,d,ok,v⟩
    rw [longest_iff.mpr ok]
    exact v
  next no => exact ⟨fun h => (by cases h),fun h => False.elim (no h.1)⟩

theorem no_literal (bound : (s.dropWhile space).length ≤ 1024)
    (invalid : ∀ m, m ≤ (s.dropWhile space).length → decimal ((s.dropWhile space).take m) = none) :
    parseFloat s = some .nan :=
  parseFloat_iff.mpr ⟨bound,none,invalid,rfl⟩

theorem unrounded (chosen : Longest (s.dropWhile space) (s.dropWhile space).length d)
    (unsupported : evaluate d = none) : parseFloat s = none := by
  rw [parseFloat]
  dsimp only
  split
  · rw [longest_iff.mpr chosen,unsupported]
  · rfl

end JsProof.Test262.NumericPrefix
