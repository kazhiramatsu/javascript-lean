import Test262ArrayViewConcatObserve
import Test262ArrayViewConcatPlan

/-!
The host premise applies only to the source's remainder after
Math.pow. At unsigned widths an exact same-value typed store is
equivalent to this premise. No power bound or rounding rule is imposed
on Math.pow itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayViewConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open Arrays (maxLength)
open CountedLoop (value Increment)
open DataViews (Bytes zeros)
open TypedArrayResize (format codec)
open ArrayConcat.Indexed (Input Expanded SameObjectTwice expanded paired)
open TypedArrays.Naturals (Exact)
set_option exponentiation.threshold 4096
open Objects.Compound.Power (Engine)
open TypedArrays.Naturals (Preserved unsigned_iff)
open Compound.ArithmeticNumber (remainder)

def FitsWidth (x : Number) (e : Element) :=
  ∃ k, k < 256^(format e).width ∧ x = .ofNat k

def Unchanged (e : Element) :=
  ∀ x, Preserved (format e) x ↔ FitsWidth x e

def Host (impl : Engine) (n : Nat) (e : Element) : Option Nat → Prop
  | none => True
  | some p => ∃ x, remainder (.ofNat n) (impl (.ofNat 2) (.ofNat p)) = some x ∧
      FitsWidth x e

def RightHand (impl : Engine) (n : Nat) (xs : Nat → Nat) : Option Nat → Prop
  | none => ∀ i, i < n → xs i = i
  | some p => ∀ i, i < n →
      remainder (.ofNat n) (impl (.ofNat 2) (.ofNat p)) = some (.ofNat (xs i))

structure Scenario (impl : Engine) (e : Element) (n k shown : Nat) (little : Bool)
    (m : Option Nat) : Prop where
  power : m ≠ none → Unchanged e
  results : ∃ xs h t, RightHand impl n xs m ∧ Assertions e n k shown little xs h t

theorem kept {e : Element} {p n : Nat} (allowed : admissible n e (some p) = true) : Unchanged e := by
  cases e <;> simp only [admissible] at allowed <;> first | contradiction | skip
  all_goals
    intro x
    exact unsigned_iff (f:=format _) rfl rfl rfl (by decide) x

theorem filled {impl : Engine} {e : Element} {n : Nat} {m : Option Nat}
    (allowed : admissible n e m = true) (host : Host impl n e m) :
    ∃ xs : Nat → Nat, RightHand impl n xs m ∧ ∀ i, i < n → Exact (format e) (xs i) := by
  cases m with
  | some p =>
    obtain ⟨x,computed,k,small,eq⟩ := host
    subst x
    exact ⟨fun _ => k, fun _ _ => computed,
      fun _ _ => (kept allowed (.ofNat k)).mpr ⟨k,small,rfl⟩⟩
  | none =>
    refine ⟨fun i => i,fun _ _ => rfl,?_⟩
    intro i lt
    cases e <;> simp only [admissible] at allowed <;> first | contradiction | skip
    · exact TypedArrays.Naturals.half (Nat.lt_of_lt_of_le lt (of_decide_eq_true allowed))
    · exact TypedArrays.Naturals.single (Nat.lt_of_lt_of_le lt (of_decide_eq_true allowed))
    · exact TypedArrays.Naturals.double _

theorem scenario {impl : Engine} {e : Element} {n k shown : Nat} {m : Option Nat}
    (allowed : admissible n e m = true) (host : Host impl n e m) (bounded : n ≤ maxLength)
    (small : shown ≤ maxLength) (eq : max k 1 = shown) (little : Bool) :
    Scenario impl e n k shown little m := by
  constructor
  · intro ne
    cases m with
    | none => exact False.elim (ne rfl)
    | some => exact kept allowed
  · obtain ⟨xs,rule,exact⟩ := filled allowed host
    obtain ⟨h,t,ans⟩ := assertions e n little bounded exact small eq
    exact ⟨xs,h,t,rule,ans⟩
end JsProof.Test262.ArrayViewConcat
