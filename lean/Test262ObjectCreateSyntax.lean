import Test262ObjectLineage
import ObjectCreate
import ObjectDefineProperty
import Test262DescriptorOperations

/-!
Script expressions for Object.create with effectful descriptors. Bindings,
property names and callbacks have separate productions. Construction and
lookup retain their own input objects until the effect actually occurs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ObjectBox.lexAll

inductive Base where
  | slot (name : String)
  | math | json | global
  deriving Repr, Lean.ToExpr

inductive Leaf where
  | empty
  | constant (v : V)
  | setter (dest : String)
  deriving Repr, Lean.ToExpr

inductive Identity where
  | same (obj : Base)
  | inherits (ctor : String)
  | arguments
  deriving Repr, Lean.ToExpr

inductive Body where
  | leaf (body : Leaf)
  | factory (body : Leaf)
  | descriptor (entries : List (Key × V))
  | observe (dest : String) (test : Identity)
  | counter (dest : String) (throwAt : Option Nat)
  | sum
  deriving Repr, Lean.ToExpr

inductive Expr where
  | literal (v : V)
  | ref (b : Base)
  | blank
  | put (obj : Expr) (k : Key) (value : Expr)
  | function (body : Body)
  | array
  | arguments
  | construct (ctor : String) (args : List V)
  | own (b : Base) (k : Key)
  | lookup (b : Base) (k : Key)
  | snapshot (b : Base) (k : Key)
  | typeOf (x : Expr)
  | strict (x y : Expr)
  | both (x y : Expr)
  deriving Repr, Lean.ToExpr

structure Create where
  nullProto : Bool
  properties : Option Expr
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (x : String) (init : Expr)
  | create (dest : Option String) (spec : Create)
  | throws (range : Bool) (dest : Option String) (spec : Create)
  | define (b : Base) (k : Key) (desc : Expr)
  | assign (b : Base) (k : Key) (value : Expr)
  | remove (b : Base) (k : Key)
  | enumerate (loopName : String) (b : Base) (k : Key) (flagName : String)
  | assert (expr : Expr)
  | same (lhs rhs : Expr)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

def fieldName (x : String) : Bool :=
  ["value","writable","enumerable","configurable","get","set","prop","prop1","prop2",
    "x","y","z"].contains x

def fieldKey (k : Key) : Bool :=
  ["value","writable","enumerable","configurable","get","set","prop","prop1","prop2",
    "x","y","z"].any fun x => decide (k = key x)

def binding (x : String) : Bool := !fieldName x && Realm.scriptIdentifier x &&
  x != "prototype" && x != "verifyProperty" && x != "isConstructor" &&
  x != "allowProxyTraps"

theorem disjoint {x : String} (ok : binding x = true) : fieldName x = false := by
  cases h : fieldName x with
  | false => rfl
  | true => rw [binding,h] at ok; cases ok
end JsProof.Test262.ObjectCreate
