import ObjectExoticPrimitive
import Test262CompoundNumbers
import Test262ObjectBoxValues
import Test262RelationOrderRealm

/-!
Only the fresh ordinary object literal is coerced. The well-known toPrimitive hook is absent. The number hint selects valueOf first, which returns the receiver, then toString. In this realm there is no @@toStringTag override. The heap after valueOf is threaded into the second lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationRhs
open Values (Text Datum Number)
open Objects
open RelationOrder (V key)

open ObjectBox (Brand World)
open Objects.Conversion (valueOfKey toStringKey)
open JsProof.Test262.Compound.ArithmeticNumber (run unsigned signed)

def stringify := ObjectBox.initial.nodes.length
def identity := Brand.ordinary.method

def realm : World :=
  let (_,h) := ObjectBox.initial.allocate (ObjectBox.functionObject 0)
  let base := (ObjectBox.prototype .ordinary).put toStringKey
    (.data (.object stringify) true false true)
  h.setNode Brand.ordinary.prototype base

def input := realm.allocate {prototype := some Brand.ordinary.prototype}
def receiver : V := .object input.1

def operations : Objects.Conversion.Operations ObjectBox.State where
  get h i k := do
    let v ← ObjectBox.read h i k
    pure (.normal v,h)
  callable _ v := decide (v = .object stringify ∨ v = .object identity)
  call h fn self args := do
    guard args.isEmpty
    if fn = .object identity then
      let (v,t) ← ObjectBox.valueOf h self
      pure (.normal v,t)
    else if fn = .object stringify then pure (.normal (← ObjectBox.display h false self),h)
    else none

def first : World := ObjectBox.record input.2 (.convert .valueOf receiver (.normal input.1))

def label := RelationOrder.units "[object Object]"

theorem lookup_order :
    operations.get input.2 input.1 (.symbol 0) = some (.normal .undef,input.2) ∧
    operations.get input.2 input.1 valueOfKey = some (.normal (.object identity),input.2) ∧
    operations.call input.2 (.object identity) receiver [] = some (.normal receiver,first) ∧
    operations.get first input.1 toStringKey = some (.normal (.object stringify),first) ∧
    operations.call first (.object stringify) receiver [] = some (.normal (.primitive (.text label)),first) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def toPrimitive :=
  Objects.Conversion.Exotic.run operations 0 input.2 (some .number) receiver

theorem converted :
    Objects.Conversion.Exotic.Converts operations 0 input.2 (some .number) receiver
      (.normal (.primitive (.text label)),first) :=
  Objects.Conversion.Exotic.run_iff.mp rfl

theorem invalid_numeric_text : NumericText.toNumber label = some .nan := by rfl

theorem nan_shift (amount : Number) :
    run .nan amount .shl = some Number.posZero := by
  change some (Number.ofInt (signed (((0 : Nat) <<< (unsigned amount % 32)) % 2^32))) = _
  rw [Nat.zero_shiftLeft]; rfl

def shift (amount : Number) : Option Number := do
  let (.normal (.primitive (.text s)),_) ← toPrimitive | none
  let n ← NumericText.toNumber s
  run n amount .shl

theorem always_zero (amount : Number) : shift amount = some Number.posZero := by
  have coerced : toPrimitive = some (.normal (.primitive (.text label)),first) :=
    Objects.Conversion.Exotic.run_iff.mpr converted
  rw [shift,coerced]
  change (NumericText.toNumber label).bind (fun n => run n amount .shl) = _
  rw [invalid_numeric_text]
  exact nan_shift amount

end JsProof.Test262.RelationRhs
