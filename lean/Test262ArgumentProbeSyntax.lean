import Test262ArgumentsMethods

/-! Single-observation calls with no retained mutable binding. A
function object is visible only to the call that can compare it with
its own callee. Calls share no observations of their local mutations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentProbes
open Objects DescriptorScripts

inductive Slot where
  | callee
  | size
  deriving Repr, Lean.ToExpr

def Slot.key : Slot → Key
  | .callee => ArgumentScripts.calleeKey
  | .size => Assign.lengthKey

inductive Operation where
  | escape
  | read (slot : Slot)
  | own (slot : Slot)
  | hidden (slot : Slot)
  | erase (slot : Slot)
  | replace (slot : Slot) (value : Scalar)
  | constructorPrototype
  | nested (params : List String)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | fn
  | rootObject
  | value (v : Scalar)
  deriving Repr, Lean.ToExpr

inductive Check where
  | completes
  | truthy
  | throws
  | same (v : Expected)
  | field (slot : Slot) (v : Expected)
  | verifyEnumerable (slot : Slot) (expected : Bool)
  | throwsOnWrite (slot : Slot)
  deriving Repr, Lean.ToExpr

structure Probe where
  operation : Operation
  actuals : List Scalar
  check : Check
  deriving Repr, Lean.ToExpr

abbrev Program := List Probe

end JsProof.Test262.ArgumentProbes
