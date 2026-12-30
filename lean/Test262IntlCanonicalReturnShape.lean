import ObjectArrayDescriptor
import ObjectArrayCallbackPlan
import ObjectIntlCanonicalResult

/-!
A length update to a different in-range natural value cannot be
ignored as an identical descriptor by OrdinaryDefineOwnProperty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalReturn
open Values Objects


open Assign (lengthKey)
open Arrays (lengthDesc withLength)
open ArrayCallback (indexValue)
open Intl.Canonical (output)
theorem differentLength {n k : Nat} (ne : n ≠ k) (sn : n ≤ Arrays.maxLength)
    (sk : k ≤ Arrays.maxLength) : some (lengthDesc n true) ≠ some (lengthDesc k true) := by
  intro eq
  let read : Option Descriptor → Option Nat
    | some (.data (.primitive (.number x)) ..) => Arrays.asLength x
    | _ => none
  have got : Arrays.asLength (.ofNat n) = Arrays.asLength (.ofNat k) := congrArg read eq
  rw [Arrays.asLength_natural sn,Arrays.asLength_natural sk] at got
  exact ne (Option.some.inj got)

theorem install {o : Object} {n k : Nat} (size : o.own lengthKey = some (lengthDesc n true))
    (ne : some (lengthDesc n true) ≠ some (lengthDesc k true)) :
    Objects.Properties.install o lengthKey (lengthDesc k true) = withLength o k true := by
  rw [Objects.Properties.install,size,ite_eq_right ne]
  rfl

theorem permitted (o : Object) (v w : Objects.Value) (next : Option Bool) (ok : next.getD true = true) :
    Objects.Properties.Allowed o.extensible (some (.data v true false false))
      {value:=some w,writable:=next} (.data w true false false) := by
  cases next with
  | none => exact ⟨rfl,.inr ⟨⟨rfl,rfl⟩,.inl rfl⟩,rfl⟩
  | some b =>
    cases b
    · cases ok
    · exact ⟨rfl,.inr ⟨⟨rfl,rfl⟩,.inl rfl⟩,rfl⟩

theorem fields (k : Nat) : Arrays.lengthFields {value:=some (indexValue k)} k =
    ({value:=some (indexValue k)} : Objects.Properties.Fields) := rfl

theorem provisionalFields (k : Nat) : Arrays.provisional {value:=some (indexValue k)} k =
    ({value:=some (indexValue k),writable:=some true} : Objects.Properties.Fields) := rfl

theorem permit {o : Object} {n k : Nat} (size : o.own lengthKey = some (lengthDesc n true))
    (ne : some (lengthDesc n true) ≠ some (lengthDesc k true)) :
    Objects.Properties.Applied o lengthKey (Arrays.lengthFields {value:=some (indexValue k)} k)
      (withLength o k true) := by
  refine ⟨_,?_,install size ne⟩
  rw [size,fields]
  exact permitted o (indexValue n) (indexValue k) none rfl

theorem permitDown {o : Object} {n k : Nat} (size : o.own lengthKey = some (lengthDesc n true))
    (ne : some (lengthDesc n true) ≠ some (lengthDesc k true)) :
    Objects.Properties.Applied o lengthKey (Arrays.provisional {value:=some (indexValue k)} k)
      (withLength o k true) := by
  refine ⟨_,?_,install size ne⟩
  rw [size,provisionalFields]
  exact permitted o (indexValue n) (indexValue k) (some true) rfl

theorem grow {o : Object} {n k : Nat} (size : o.own lengthKey = some (lengthDesc n true))
    (lt : n < k) (small : k ≤ Arrays.maxLength) :
    Arrays.changeSize o n true {value:=some (indexValue k)} k = (true,withLength o k true) :=
  (Arrays.grow_iff (Nat.le_of_lt lt)).mpr (permit size
    (differentLength (Nat.ne_of_lt lt) (Nat.le_trans (Nat.le_of_lt lt) small) small))

theorem decrease (x y : Text) :
    Arrays.changeSize (withLength (output 1 [x,y]) 3 true) 3 true
      {value:=some (indexValue 2)} 2 = (true,output 1 [x,y]) := by
  have ok := permitDown (o:=withLength (output 1 [x,y]) 3 true) (n:=3) (k:=2)
    rfl (differentLength (by decide) (by decide) (by decide))
  rw [Arrays.shrink (by decide : 2 < 3) ok]
  rfl

end JsProof.Test262.IntlCanonicalReturn
