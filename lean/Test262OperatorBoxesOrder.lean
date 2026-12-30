import Test262OperatorBoxesInput

/-!
Calls are stored newest-first with receiver and argument lists. Neither case-variant of the extra method name participates in the number or default preference, for an arbitrary implementation of that method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxes
set_option maxHeartbeats 1800000
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key flag str num)
open BinaryScript (State World record Step Closure Delivery)
open GeneratorMeta (ascii)

def primitive (input : Input) (hint : Option Conversion.Hint) :
    Option (Objects.Completion V × List BinaryScript.Call) := do
  let (v,t) ← init initial input
  let (result,w) ← Conversion.Exotic.run conversion arithmetic.symbol t hint v
  pure (result,w.extra.calls)

def id := initial.nodes.length
-- Ordinary functions allocate two objects each, the function and its prototype.
def entered (ordinal : Nat) : BinaryScript.Call := ⟨id + (2 * ordinal - 1),.object id,[]⟩
def inherited (method : ObjectId) : BinaryScript.Call := ⟨method,.object id,[]⟩

def named (upper : Bool) (unused : Delivery) (s : Text) (value : Option Delivery) :=
  Input.localObject "myobj1"
    ⟨upper,unused,some (.value (.primitive (.text s))),value⟩

theorem prefers_value (upper unused s n hint) (usual : hint = none ∨ hint = some Conversion.Hint.number) :
    primitive (named upper unused s (some (.value (.primitive (.number n))))) hint =
      some (.normal (.primitive (.number n)),[entered 3]) := by
  rcases usual with rfl | rfl <;> cases upper <;> rfl

theorem object_fallback (upper unused s hint) (usual : hint = none ∨ hint = some Conversion.Hint.number) :
    primitive (named upper unused s (some .emptyObject)) hint =
      some (.normal (.primitive (.text s)),[entered 2,entered 3]) := by
  rcases usual with rfl | rfl <;> cases upper <;> rfl

theorem inherited_value (upper unused s hint) (usual : hint = none ∨ hint = some Conversion.Hint.number) :
    primitive (named upper unused s none) hint =
      some (.normal (.primitive (.text s)),[entered 2,inherited ObjectBox.Brand.ordinary.method]) := by
  rcases usual with rfl | rfl <;> cases upper <;> rfl

theorem no_override (upper unused hint) (usual : hint = none ∨ hint = some Conversion.Hint.number) :
    primitive (.localObject "myobj1" ⟨upper,unused,none,none⟩) hint =
      some (.normal (str "[object Object]"),
        [inherited BinaryScript.stringId,inherited ObjectBox.Brand.ordinary.method]) := by
  rcases usual with rfl | rfl <;> cases upper <;> rfl

end JsProof.Test262.OperatorBoxes
