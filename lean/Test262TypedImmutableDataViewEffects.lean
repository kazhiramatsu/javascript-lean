import Test262TypedImmutableDataViewHooks
import Test262Reflexivity

/-!
Exact ordered effects. Both index callbacks append to the first dense array. The assignment creates a distinct array. A writable comparison branch records both callbacks on that second array and parses the literal 1 through the appropriate conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableDataView
open JsProof.Values JsProof.Objects
open JsProof.Objects.DataViews (Operation Slot Slots Format Access Conversions Prepares)

open Assign (indexKey lengthKey)

def record (o : Object) (index : Nat) (name : String) :=
  (Arrays.writeElement o index true (indexKey index) (label name)).2

def once := record empty 0 offsetLabel
def twice := record once 1 offsetLabel
def pair := record once 1 valueLabel

def afterFirst (f : Format) := (realm f).setNode 7 once
def afterBoth (f : Format) := (afterFirst f).setNode 7 twice
def cleared (f : Format) := reset (afterBoth f)
def companion (f : Format) := (cleared f).setNode (cleared f).extra once
def afterValue (f : Format) := (companion f).setNode (cleared f).extra pair

theorem offset_first (f : Format) : Actual (realm f) (afterFirst f) := offset_iff.mp rfl
theorem offset_second (f : Format) : Actual (afterFirst f) (afterBoth f) := offset_iff.mp rfl
theorem reset_offset (f : Format) : Actual (cleared f) (companion f) := offset_iff.mp rfl

def Returned (f : Format) :=
  Conversion.Exotic.Converts conversion Symbols.Constant.toPrimitive.id
    (companion f) (some .number) (.object valueId)
    (.normal (.primitive (.text [49])),afterValue f)

theorem reset_value (f : Format) : Returned f := Conversion.Exotic.run_iff.mp rfl

theorem one_bigint : BigIntConversion.Converted (.primitive (.text [49])) (.value 1) :=
  BigIntConversion.conversion_iff.mp rfl

theorem one_number : ops.codec.asNumber (.primitive (.text [49])) =
    some (.normal (.ofNat 1)) := by kernel_rfl

def Reads (h : Memory) (id : ObjectId) (key : Key) (v : Objects.Value) :=
  ∀ call : Calls ObjectId, Get call h id key (.object id) 2 (.normal v,h)

def Seen (f : Format) :=
  let h := afterBoth f
  h.extra = 7 ∧ h.node h.extra = some twice ∧
  Reads h h.extra lengthKey (.primitive (.number (.ofNat 2))) ∧
  Reads h h.extra (indexKey 0) (label offsetLabel) ∧
  Reads h h.extra (indexKey 1) (label offsetLabel)

theorem observed (f : Format) : Seen f := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> intro call <;> apply get_iff.mpr <;> rfl

def Empty (h : Memory) :=
  h.node h.extra = some empty ∧ Reads h h.extra lengthKey (.primitive (.number .posZero))

theorem replaced (f : Format) :
    Empty (cleared f) ∧ (cleared f).extra ≠ 7 ∧ (cleared f).node 7 = some twice := by
  refine ⟨⟨rfl,fun _ => get_iff.mpr rfl⟩,?_,rfl⟩
  exact (by decide : 14 ≠ 7)

theorem mutable_log (f : Format) :
    Reads (afterValue f) 14 (indexKey 0) (label offsetLabel) ∧
    Reads (afterValue f) 14 (indexKey 1) (label valueLabel) ∧
    Reads (afterValue f) 14 lengthKey (.primitive (.number (.ofNat 2))) :=
  ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

end JsProof.Test262.TypedImmutableDataView
