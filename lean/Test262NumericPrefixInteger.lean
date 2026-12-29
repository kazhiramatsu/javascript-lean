import Test262NumericPrefixRadix

/-!
ECMA-262 §19.2.5. ToInt32 uses the binary64 unit count.
An invalid radix or absent digit gives NaN. Exact replay rejects the
discretionary cases only after ruling out these earlier returns.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values

open NumericText (Digits sign space)

-- The policy can reject, or provide an explicit candidate for the
-- implementation-approximated branch. Standard proofs pass reject.
abbrev Policy := Nat → Nat → Option Nat
def reject : Policy := fun _ _ => none
def literal : Policy := fun _ value => some value

def prescribed (r n : Nat) :=
  r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16 ∨ r = 32 ∨ r = 10 ∧ n < 10^20

instance exactDigits (r n : Nat) : Decidable (prescribed r n) := by
  unfold prescribed
  infer_instance

def select (p : Policy) (r n : Nat) : Option Nat :=
  if prescribed r n then some n else p r n

theorem select_reject : select reject r n = some k ↔ prescribed r n ∧ n = k := by
  rw [select]
  split
  next yes => exact ⟨fun eq => ⟨yes,Option.some.inj eq⟩,fun h => congrArg some h.2⟩
  next no => exact ⟨fun eq => (by cases eq),fun h => False.elim (no h.1)⟩

theorem select_exact (h : prescribed r n) : select p r n = some n := by
  rw [select,ite_eq_left h]

theorem select_option (no : ¬prescribed r n) : select p r n = p r n := by
  rw [select,ite_eq_right no]

def numeric (p : Policy) (negative : Bool) (r : Nat) (d : Digits) : Option Number := do
  if d.count = 0 then return .nan
  let value ← select p r d.value
  Decimal.ofRatio negative value 1

def Numeric (p : Policy) (negative : Bool) (r : Nat) (d : Digits) (x : Number) : Prop :=
  if d.count = 0 then x = .nan
  else ∃ value, select p r d.value = some value ∧ Decimal.Rounded negative value 1 x

theorem numeric_iff : numeric p neg r d = some x ↔ Numeric p neg r d x := by
  unfold numeric Numeric
  split
  next => exact ⟨fun ok => (Option.some.inj ok).symm,fun e => congrArg some e.symm⟩
  next =>
    cases which : select p r d.value with
    | none =>
      refine ⟨fun h => (by cases h),?_⟩
      rintro ⟨_,h,_⟩
      cases h
    | some n =>
      refine ⟨fun h => ⟨n,rfl,(Decimal.ofRatio_iff _ _ _ _).mp h⟩,?_⟩
      rintro ⟨v,eq,ok⟩
      cases Option.some.inj eq
      exact (Decimal.ofRatio_iff _ _ _ _).mpr ok

def parseInt (p : Policy) (s : Text) (radix : Number) : Option Number :=
  let parts := sign (s.dropWhile space)
  if parts.2.length ≤ 1024 then
    match choose (DynamicUnary.int32 radix) parts.2 with
    | none => some .nan
    | some (r,t) => numeric p parts.1 r (digits r 0 0 t)
  else none

def Integer (p : Policy) (s : Text) (radix x : Number) : Prop :=
  let parts := sign (s.dropWhile space)
  parts.2.length ≤ 1024 ∧
    match choose (DynamicUnary.int32 radix) parts.2 with
    | none => x = .nan
    | some (r,t) => ∃ d, Reads r 0 0 t d ∧ Numeric p parts.1 r d x

theorem parseInt_iff : parseInt p s radix = some x ↔ Integer p s radix x := by
  unfold parseInt Integer
  dsimp only
  split
  next bound =>
    cases choose (DynamicUnary.int32 radix) (sign (s.dropWhile space)).2 with
    | none => exact ⟨fun ok => ⟨bound,(Option.some.inj ok).symm⟩,fun h => congrArg some h.2.symm⟩
    | some pair =>
      obtain ⟨r,t⟩ := pair
      refine ⟨fun ok => ⟨bound,_,reads_digits _ _ _ _,numeric_iff.mp ok⟩,?_⟩
      rintro ⟨_,d,scan,ok⟩
      exact numeric_iff.mpr (scan.eq.symm ▸ ok)
  next no => exact ⟨fun h => (by cases h),fun ok => False.elim (no ok.1)⟩

theorem Numeric.prescribed_value (answer : Numeric reject neg r d x) (read : d.count ≠ 0) :
    prescribed r d.value ∧ Decimal.Rounded neg d.value 1 x := by
  rw [Numeric,ite_eq_right read] at answer
  obtain ⟨_,eq,rounded⟩ := answer
  obtain ⟨yes,e⟩ := select_reject.mp eq
  cases e
  exact ⟨yes,rounded⟩

theorem Numeric.every (a : Numeric reject neg r d x) (p : Policy) : Numeric p neg r d x := by
  rw [Numeric]
  split
  next h => rw [Numeric,ite_eq_left h] at a; exact a
  next no =>
    obtain ⟨yes,round⟩ := a.prescribed_value no
    exact ⟨_,select_exact yes,round⟩

theorem no_approximation (ok : parseInt reject s r = some x) (p : Policy) :
    parseInt p s r = some x := by
  obtain ⟨bound,h⟩ := parseInt_iff.mp ok
  refine parseInt_iff.mpr ⟨bound,?_⟩
  split at h
  · exact h
  · obtain ⟨d,read,num⟩ := h
    exact ⟨d,read,num.every p⟩

end JsProof.Test262.NumericPrefix
