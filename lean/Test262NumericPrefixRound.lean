import Test262Decimal

/-!
ECMA-262 §§12.9.3 and 7.1.4.1.3. Accept a larger decimal integer only
when truncating after twenty significant places and incrementing there
both give the same binary64 result as rounding the full integer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values

namespace DecimalToken

-- Unit at the twentieth significant position, or 1 for inputs with
-- at most twenty digits. Larger lexical widths are outside this subset.
def factor (m : Nat) : Option Nat :=
  if m < 10^20 then some 1 else if m < 10^21 then some 10 else
  if m < 10^22 then some 100 else if m < 10^23 then some 1000 else none

def Width (m f : Nat) : Prop :=
  (f = 1 ∧ m < 10^20) ∨ (f = 10 ∨ f = 100 ∨ f = 1000) ∧
    10^19 * f ≤ m ∧ m < 10^20 * f

theorem width (h : factor m = some f) : Width m f := by
  unfold factor at h
  split at h
  next small => cases h; exact .inl ⟨rfl,small⟩
  next l =>
    split at h
    next a => cases h; exact .inr ⟨.inl rfl,Nat.le_of_not_gt l,a⟩
    next m1 =>
      split at h
      next b => cases h; exact .inr ⟨.inr (.inl rfl),Nat.le_of_not_gt m1,b⟩
      next m2 =>
        split at h
        next c => cases h; exact .inr ⟨.inr (.inr rfl),Nat.le_of_not_gt m2,c⟩
        next => cases h

def lower (m f : Nat) := m / f * f

def Candidate (m f n : Nat) : Prop :=
  n = m ∨ m % f ≠ 0 ∧ (n = lower m f ∨ n = lower m f + f)

def Universal (m f : Nat) (x : Number) : Prop :=
  ∀ n, Candidate m f n → Decimal.Rounded false n 1 x

def agrees (m f : Nat) (x : Number) : Bool :=
  if m % f = 0 then true else decide
    (Decimal.ofRatio false (lower m f) 1 = some x ∧
     Decimal.ofRatio false (lower m f + f) 1 = some x)

theorem universal_iff : Universal m f x ↔
    Decimal.ofRatio false m 1 = some x ∧ agrees m f x = true := by
  rw [agrees]
  constructor
  · intro good
    refine ⟨(Decimal.ofRatio_iff _ _ _ _).mpr (good _ (.inl rfl)),?_⟩
    split
    next => rfl
    next nz =>
      rw [decide_eq_true_eq,Decimal.ofRatio_iff,Decimal.ofRatio_iff]
      exact ⟨good _ (.inr ⟨nz,.inl rfl⟩),good _ (.inr ⟨nz,.inr rfl⟩)⟩
  · rintro ⟨first,rest⟩ n (rfl|⟨nz,choice⟩)
    · exact (Decimal.ofRatio_iff _ _ _ _).mp first
    · rw [ite_eq_right nz,decide_eq_true_eq,Decimal.ofRatio_iff,Decimal.ofRatio_iff] at rest
      cases choice with
      | inl eq => rw [eq];exact rest.1
      | inr eq => rw [eq];exact rest.2

def read (m : Nat) : Option Number := do
  let f ← factor m
  let x ← Decimal.ofRatio false m 1
  if agrees m f x then some x else none

theorem read_iff : read m = some x ↔ ∃ f, factor m = some f ∧ Universal m f x := by
  unfold read
  constructor
  · intro ok
    cases w : factor m with
    | none => rw [w] at ok; cases ok
    | some f =>
      rw [w] at ok
      dsimp only [Bind.bind,Option.bind] at ok
      cases v : Decimal.ofRatio false m 1 with
      | none => rw [v] at ok; cases ok
      | some y =>
        rw [v] at ok
        dsimp only at ok
        split at ok
        next good => cases ok; exact ⟨f,rfl,universal_iff.mpr ⟨v,good⟩⟩
        next => cases ok
  · rintro ⟨f,w,u⟩
    obtain ⟨first,rest⟩ := universal_iff.mp u
    rw [w]
    dsimp only [Bind.bind,Option.bind]
    rw [first]
    dsimp only
    rw [ite_eq_left rest]

theorem stable (h : read m = some x) :
    ∃ f, Width m f ∧ ∀ n, Candidate m f n → Decimal.Rounded false n 1 x := by
  obtain ⟨f,w,ok⟩ := read_iff.mp h
  exact ⟨f,width w,ok⟩

end DecimalToken

end JsProof.Test262.NumericPrefix
