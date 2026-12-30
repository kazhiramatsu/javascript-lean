import ObjectIntlRows
import ObjectIntlLocaleList
import Test262DecimalEquiv
import NumberOrder

/-!
An ordinary indexed for-loop over an unmodified dense array. Even
the terminating test reads the current length. The increment uses
binary64 arithmetic, including the rounding proof from Decimal.
This form is shared by the indexed language-tag harness and the case
that invokes getCanonicalLocales for each array element.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageTags
open Values Objects


open ArrayCallback.Dense (base buffer data Suffix start)
open Intl.Locales (present)
open Decimal (scale)

def increment (v : Number) : Option Number := do
  let (false,n) ← v.finiteUnits | none
  Decimal.ofRatio false (n+scale) scale

theorem increases {i} (small : i+1 ≤ 2^53) :
    increment (.ofNat i) = some (.ofNat (i+1)) := by
  have exactInput := Number.natural_exact (Nat.le_trans (Nat.le_succ i) small)
  have rounded := Decimal.finite_roundtrip (Number.natural_exact small)
  rw [Nat.succ_mul] at rounded
  rw [increment,exactInput]
  exact rounded

variable {S : Type}
def Size (call : Calls S) (h : Heap S) (i n : Nat) :=
  (base call).get h i Assign.lengthKey = some (.normal (ArrayCallback.indexValue n),h)

inductive Indexed (call : Calls S) (h : Heap S) (a n : Nat) (P : Objects.Value → Prop) :
    Nat → List Objects.Value → Prop where
  | stop {k} : Size call h a n → (Number.ofNat k).lt (.ofNat n) = false →
      Indexed call h a n P k []
  | step {k v vs} : Size call h a n → (Number.ofNat k).lt (.ofNat n) = true →
      (base call).get h a (Assign.indexKey k) = some (.normal v,h) →
      P v → increment (.ofNat k) = some (.ofNat (k+1)) →
      Indexed call h a n P (k+1) vs → Indexed call h a n P k (v::vs)

theorem iterate {xs ys : List Objects.Value} {P : Objects.Value → Prop} {q : Objects.Value → Bool}
    {a k p} {h : Heap S} (call : Calls S) (slot : h.node a = some (buffer p xs))
    (bound : xs.length ≤ Arrays.maxLength)
    (suff : Suffix xs k ys) (checked : ys.all q = true)
    (proof : ∀ x, q x = true → P x) : Indexed call h a xs.length P k ys := by
  have small : xs.length ≤ 2^53 := Nat.le_trans bound (by decide)
  have size : Size call h a xs.length := (data call slot (key:=Assign.lengthKey)
    (x:=ArrayCallback.indexValue xs.length) (w:=true) (c:=false) (e:=false) rfl).2
  induction ys generalizing k with
  | nil =>
    have eq : k = xs.length := suff.1
    refine .stop size ?_
    rw [eq,Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl _)]
  | cons y ys ih =>
    obtain ⟨below,found,more⟩ := suff.next
    rw [List.all_cons,Bool.and_eq_true] at checked
    refine .step size ?_ (present call slot bound below found).get
      (proof y checked.1) (increases (Nat.le_trans below small)) (ih more checked.2)
    rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt below) small) small]
    exact decide_eq_true below

end JsProof.Test262.IntlLanguageTags
