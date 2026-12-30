import ObjectStringEntries
import ObjectStringConversion
import NumberPrecision

/-!
The short-offset branch tests a string's length against numeric 3. Use the ordinary non-enumerable length descriptor on its boxed string and exact small natural Number conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateZone
open Values (Text Number)
open Assign (lengthKey wrapper)

def suffix (s : Text) := if s.length = 3 then s ++ [58,48,48] else s
def measured (s : Text) := Strings.allowed s && decide (s.length ≤ Arrays.maxLength)

def size (s : Text) := Value.primitive (.number (.ofNat s.length))

structure Sized (s : Text) : Prop where
  boxed : ∀ proto, ∃ obj, wrapper proto (.primitive (.text s)) = some obj ∧
    obj.own lengthKey = some (.data (size s) false false false) ∧
    ∀ {h : Heap Unit} {i}, h.node i = some obj →
      ∀ call, Get call h i lengthKey (.primitive (.text s)) 2 (.normal (size s),h)
  compare : Number.ofNat s.length = Number.ofNat 3 ↔ s.length = 3
  outcome : suffix s =
    if Number.ofNat s.length = Number.ofNat 3 then s ++ [58,48,48] else s

theorem sized {s} (ok : measured s = true) : Sized s := by
  rw [measured,Bool.and_eq_true,decide_eq_true_eq,Strings.allowed,Bool.and_eq_true] at ok
  have iff : Number.ofNat s.length = Number.ofNat 3 ↔ s.length = 3 :=
    ⟨Number.natural_injective (Nat.le_trans ok.2 (by decide)) (by decide),congrArg Number.ofNat⟩
  refine ⟨?_,iff,?_⟩
  · intro proto
    have allowed : s.length ≤ 4294967295 ∧ s.all (fun u => u < 65536) = true := ⟨ok.2,ok.1.1⟩
    have success : ∃ obj, wrapper proto (.primitive (.text s)) = some obj := by
      rw [wrapper,ite_eq_left allowed];exact ⟨_,rfl⟩
    obtain ⟨obj,made⟩ := success
    have own : obj.own lengthKey = some (.data (size s) false false false) := by
      rw [StringIndex.wrapper made]
      rfl
    exact ⟨obj,made,own,fun {_ _} hit _ =>
      ⟨some ⟨_,.data (size s) false false false⟩,.own hit own,.data⟩⟩
  · by_cases h : s.length = 3
    · rw [suffix,ite_eq_left h,ite_eq_left (iff.mpr h)]
    · rw [suffix,ite_eq_right h,ite_eq_right (fun yes => h (iff.mp yes))]

end JsProof.Objects.Intl.DateZone
