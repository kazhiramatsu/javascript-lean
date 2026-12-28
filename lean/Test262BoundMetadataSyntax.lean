import Test262Descriptor
import ObjectBoundMetadataRules
import ObjectDelete
import ObjectPrototypeChange

/-! A sequential script with fresh function bindings. Captured
expressions in bind are inert literals. Only the number of arguments
after thisArg can be observed here. The returned wrapper itself is
never called. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundMetadata
open Objects
open Values (Datum Number Text)
open DescriptorScripts (Probe)

inductive Slot where
  | name | length
  deriving Repr, Lean.ToExpr

def Slot.key : Slot → Key
  | .name => BoundProperties.nameKey
  | .length => BoundProperties.lengthKey

def Slot.asValue : Slot → Objects.Value
  | .name => .primitive (.text (BoundProperties.ascii "name"))
  | .length => .primitive (.text (BoundProperties.ascii "length"))

inductive SourceValue where
  | literal (d : Datum)
  | symbol
  | box (x : Number)
  | emptyObject
  | getter
  deriving Repr, Lean.ToExpr

inductive Link where
  | member (captured : Nat)
  | borrowed (captured : Nat)
  deriving Repr, Lean.ToExpr

structure Request where
  name : String
  chain : List Link
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (name : String) (arity : Nat)
  | reserve (name : String)
  | fresh (declare : Bool) (name : String) (key : Slot) (v : SourceValue)
  | change (name : String) (key : Slot) (v : SourceValue)
  | inheritLength (name : String) (v : Datum)
  | deleteLength (name : String)
  | save (name : String) (request : Request)
  | observe (request : Request) (key : Slot) (v : Datum)
  | failure (request : Request)
  | probe (request : Request) (key : Slot) (op : Probe)
  | verify (request : Request) (key : Slot) (fields : DescriptorScripts.Expr)
  deriving Repr, Lean.ToExpr

def Command.usesHelper : Command → Bool
  | .probe .. | .verify .. => true
  | _ => false

end JsProof.Test262.BoundMetadata
