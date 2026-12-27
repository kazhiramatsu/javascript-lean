import ObjectLineage
import ObjectDefineOwn
import Test262ObjectBox

/-!
Prototype identity Scripts. Evaluate arguments explicitly, including the
array elements in Reflect.construct. Keep ordinary construction, calls and
Reflect construction separate. Never assume a field called "prototype"
has the same value as the object's internal link.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ObjectBox.lexAll

inductive Init where
  | copy (property source : String)
  | capture (property source : String)
  | reader (property : String)
  | args (property : String)
  | note (dest : String)
  deriving Repr, Lean.ToExpr

inductive FunctionKind where
  | ordinary (params : List String) (body : List Init)
  | arguments
  | sum (left right : String)
  | subclass
  deriving Repr, Lean.ToExpr

inductive Atom where
  | primitive (x : V)
  | symbol (description : V)
  | reference (x : String)
  | intrinsic (x : String)
  | scriptThis
  | literal (fields : List (Key × V))
  | array (items : List V)
  | function (body : FunctionKind)
  deriving Repr, Lean.ToExpr

structure Operand where
  atom : Atom
  path : List Key := []
  deriving Repr, Lean.ToExpr

inductive Invocation where
  | call
  | direct
  | reflect (override : Option Operand)
  deriving Repr, Lean.ToExpr

inductive Source where
  | absent
  | empty (input : Operand)
  | data (fields : List (Key × Properties.Fields))
  deriving Repr, Lean.ToExpr

inductive View where
  | typeOf
  | valueOf
  | namesLength (symbols : Bool)
  | extensible
  | stringTag
  | ownPrototype
  deriving Repr, Lean.ToExpr

inductive Term where
  | read (v : Operand)
  | inspect (view : View) (v : Operand)
  | get (reflect : Bool) (input : Operand)
  | contains (call : Bool) (receiver input : Operand)
  | test (input target : Operand)
  | create (proto : Operand) (fields : Source)
  | invoke (kind : Invocation) (target : Operand) (args : List Operand)
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (x : String) (init : Option Term)
  | function (name : String) (kind : FunctionKind)
  | subclass (name : String)
  | assign (x : String) (value : Term)
  | prototype (x : String) (value : Term)
  | same (positive : Bool) (lhs rhs : Term)
  | assert (v : Term)
  | throws (v : Term)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ObjectLineage
