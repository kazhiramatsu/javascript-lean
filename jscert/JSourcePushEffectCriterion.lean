import JSourcePushEffectBoundary

/-! Classify every Number for which the ES5 and modern push length conversions agree, including negative multiples and infinities. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


set_option exponentiation.threshold 4096
open Objects.ArraySearch (Offset truncate toLength limit length_nat)

def Push.whole : Offset → Int
  | .natural n => n
  | .negative n => -((n : Int) + 1)
  | .posInfinity | .negInfinity => 0

theorem Push.truncate_eq (x : Number) : truncated x = Push.whole (truncate x) := by
  unfold truncated truncate
  cases e : x.finiteUnits with
  | none => cases x with
    | nan => rfl
    | signed b _ => cases b <;> rfl
  | some pair =>
    obtain ⟨b,n⟩ := pair
    cases b
    · rfl
    · change -Int.ofNat (n / 2^1074) = Push.whole (Offset.signed true (n / 2^1074))
      cases n / 2^1074 <;> rfl

def Push.compatible : Offset → Prop
  | .natural n => n < 4294967296
  | .negative n => (n + 1) % 4294967296 = 0
  | .negInfinity => True
  | .posInfinity => False

theorem Push.offset_iff (offset : Offset) :
    Push.whole offset % 4294967296 = (toLength offset : Int) ↔
      Push.compatible offset := by
  cases offset with
  | natural n =>
    simp only [Push.whole,Push.compatible,toLength,limit]
    by_cases h : n ≤ 9007199254740991
    · rw [Nat.min_eq_left h]
      omega
    rw [Nat.min_eq_right (by omega)]
    omega
  | negative n =>
    simp only [Push.whole,Push.compatible,toLength]
    omega
  | posInfinity => simp [Push.whole,Push.compatible,toLength,limit]
  | negInfinity => simp [Push.whole,Push.compatible,toLength]

theorem Push.bounded (offset : Offset) : toLength offset ≤ limit := by
  cases offset <;> simp [toLength]
  exact Nat.min_le_right _ _

theorem Push.length_iff (x : Number) :
    Number.ofInt (truncated x % 4294967296) = Number.ofNat (toLength (truncate x)) ↔
      Push.compatible (truncate x) := by
  rw [Push.truncate_eq,← Push.offset_iff]
  let k := Push.whole (truncate x) % 4294967296
  have lo : 0 ≤ k := Int.emod_nonneg _ (by decide)
  have hi : k < 4294967296 := Int.emod_lt_of_pos _ (by decide)
  have small : k.toNat ≤ limit := by unfold limit; omega
  have raw : Number.ofInt k = Number.ofNat k.toNat := by
    rw [← Number.ofInt_ofNat]
    exact congrArg Number.ofInt (Int.toNat_of_nonneg lo).symm
  constructor
  · intro eq
    rw [raw] at eq
    have seen := congrArg (fun n => toLength (truncate n)) eq
    rw [length_nat small,length_nat (Push.bounded _)] at seen
    change k = _
    omega
  intro eq
  rw [eq]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.truncate_eq
#print axioms JsProof.JSCert.Source.Push.offset_iff
#print axioms JsProof.JSCert.Source.Push.bounded
#print axioms JsProof.JSCert.Source.Push.length_iff
