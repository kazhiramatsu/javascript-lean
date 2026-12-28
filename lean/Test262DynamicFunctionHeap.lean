import Test262DynamicFunctionSyntax
import Test262FunctionInstanceFrame

/-! The property and prototype observations of an ordinary dynamic
function. Function.prototype has a constructor link to Function and
an inherited zero length for reads after deletion. Dynamic functions
have non-enumerable own length, name and prototype keys in creation
order. An explicit target realm supplies the constructor identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFunction
open Objects
open FunctionInstance (Store)
open FunctionGate (proto functionId)
open BoundInvocation (key)
open DescriptorScripts (root prototypeKey)

def lengthDesc (n : Nat) : Descriptor :=
  .data (.primitive (.number (.ofNat n))) false false true

def constructorDesc (i : ObjectId) : Descriptor := .data (.object i) true false true

def parentNode : Object :=
  let o := FunctionGate.functionProto.put FunctionInstance.hook
    (.data (.object FunctionInstance.method) false false false)
  (o.put (key "constructor") (constructorDesc functionId)).put Assign.lengthKey (lengthDesc 0)

def base : Store := FunctionInstance.initial.setNode proto parentNode
def prototypeId := base.nodes.length
def dynamicId := prototypeId + 1

def prototypeNode : Object :=
  { prototype := some root,properties := [(key "constructor",constructorDesc dynamicId)] }

def dynamicNode (f : Code) : Object :=
  { prototype := some proto
    properties := [(Assign.lengthKey,lengthDesc f.formals.length),
      (key "name",.data (.primitive (.text (Assignments.ascii "anonymous"))) false false true),
      (prototypeKey,.data (.object prototypeId) true false false)] }

def install (f : Code) : Store :=
  let (_,h) := base.allocate prototypeNode
  (FunctionInstance.fresh h .factory (dynamicNode f)).2

theorem installed (f : Code) : (install f).node dynamicId = some (dynamicNode f) := rfl

theorem own_length (f : Code) :
    (dynamicNode f).own Assign.lengthKey = some (lengthDesc f.formals.length) := rfl

theorem length_exact (f : Code) (bound : f.formals.length ≤ 2^53) :
    (Values.Number.ofNat f.formals.length).finiteUnits =
      some (false,f.formals.length*2^1074) := Values.Number.natural_exact bound

def constructor (f : Code) :=
  FunctionInstance.resolves (install f) dynamicId (key "constructor") functionId

def member (f : Code) :=
  HasInstance.run FunctionInstance.ops (install f) (.object functionId) (.object dynamicId)

theorem constructor_lookup (f : Code) : constructor f = some (install f) := rfl
theorem member_result (f : Code) : member f = some (.normal true,install f) := rfl

theorem in_realm (f : Code) : HasInstance.ResultOf FunctionInstance.ops (install f)
    (.object functionId) (.object dynamicId) (.normal true,install f) :=
  HasInstance.run_iff.mp (member_result f)

end JsProof.Test262.DynamicFunction
