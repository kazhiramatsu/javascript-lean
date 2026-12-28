import Test262RelationOrderRules
import Test262RelationOrderRealm
import Test262RelationOrderRead
import ObjectDefineOwn

/-!
The key prototype is distinct from the internal prototype link. Function.prototype is callable even though it does not have [[Construct]]. Plain F is not callable. Both subjects may host an accessor in the admitted scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationMethod
open Values (Text Datum Number)
open Objects
open RelationOrder (InstanceOps V key units tag method)

abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

inductive Target where
  | functionProto | plain
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Input where
  | primitive (value : Datum)
  | array
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Fault where
  | type | dummy | harness
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Getter where
  | array | dummy | harness
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Reply where
  | value (v : Datum)
  | symbol | object
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Code where
  | getter (checked : Bool) (action : Getter)
  | handler (reply : Reply)
  | record
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Definition where
  | data (v : Datum)
  | callable (code : Code)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expected where
  | throws (fault : Fault)
  | same (value : Bool)
  | asserted
  | captured (count length : Nat) (first : Datum)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Step where
  define : Definition
  left : Input
  expected : Expected
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  target : Target
  steps : List Step
  deriving Repr, DecidableEq, Lean.ToExpr

def targetId : Target → ObjectId
  | .functionProto => 10
  | .plain => 26

def targetKey : Target → Key
  | .functionProto => key "prototype"
  | .plain => tag

def ctor : Fault → ObjectId
  | .type => 7
  | .dummy => 22
  | .harness => 24

end JsProof.Test262.RelationMethod
