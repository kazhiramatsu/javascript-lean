import Test262DynamicFunction
import Test262MethodLength
import ObjectDelete
import ObjectForInWalk

/-! ECMA-262 (2025) §§10.2.5 and 10.2.10 give different
configurability for prototype and length. These facts hold for every
installed code object, independently of the source-level assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicLength
open Objects
open DynamicFunction (Code dynamicId prototypeId install dynamicNode)
open DescriptorScripts (prototypeKey)

def size (f : Code) := f.formals.length
def num (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))
def probe (f : Code) (k : Key) :=
  FunctionInstance.read (install f) dynamicId k

theorem read_size (f : Code) : probe f Assign.lengthKey =
    some (.normal (num (size f)),install f) := rfl

def erased (f : Code) := (install f).setNode dynamicId ((dynamicNode f).erase Assign.lengthKey)

theorem delete_size (f : Code) : Deletion.Removed (install f) dynamicId Assign.lengthKey
    (.normal true,erased f) :=
  .erase (DynamicFunction.installed f) (DynamicFunction.own_length f) rfl

theorem inherited_zero (f : Code) :
    ((dynamicNode f).erase Assign.lengthKey).own Assign.lengthKey = none ∧
    FunctionInstance.read (erased f) dynamicId Assign.lengthKey =
      some (.normal (num 0),erased f) := ⟨rfl,rfl⟩

theorem hidden (f : Code) : ForIn.Walk ForIn.still (install f)
    (ForIn.start dynamicId) [] (install f) :=
  ForIn.sound (fuel := 32) rfl

theorem cannot_assign (f : Code) (attempt : ObjectId) :
    Test262.Properties.WriteProbe FunctionInstance.invoke (install f) dynamicId
      Assign.lengthKey (num (size f)) (.object attempt) false (install f) := by
  let m : Test262.Properties.Method := ⟨[],"anonymous","anonymous",size f⟩
  exact ((MethodFacts.unchanged m) _ _ _ _ _ attempt
    (DynamicFunction.installed f) (DynamicFunction.own_length f)).2.1

theorem non_callable (f : Code) : Objects.FunctionGate.usable FunctionInstance.callable
    (install f) (num (size f)) = false := rfl

theorem own_prototype (f : Code) : (dynamicNode f).own prototypeKey =
    some (.data (.object prototypeId) true false false) := rfl

theorem protected_prototype (f : Code) :
    Deletion.Removed (install f) dynamicId prototypeKey (.normal false,install f) :=
  .locked (DynamicFunction.installed f) (own_prototype f) rfl

def rawDelete (f : Code) (k : Key) (strict : Bool) :=
  (Deletion.remove (install f) dynamicId k).map (Deletion.enforce strict)

theorem configurable (f : Code) (strict : Bool) : rawDelete f Assign.lengthKey strict =
    some (.normal true,erased f) := rfl

theorem locked (f : Code) : rawDelete f prototypeKey true = some (.typeError,install f) ∧
    rawDelete f prototypeKey false = some (.normal false,install f) ∧
    probe f prototypeKey = some (.normal (.object prototypeId),install f) := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.DynamicLength
