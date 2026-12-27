import Test262ObjectBoxLex
import Test262ProxyCallTerms
import ObjectBoxingLaws
import ObjectArrayLiteral
import ObjectArrayDefine
import Test262NumberText
import Test262Number

/-!
Object constructor Scripts. Arguments that do not influence the Object
algorithm are restricted to closed primitive literals. Expressions that
can allocate or access a binding remain explicit in the source tree.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Brand where
  | ordinary | boolean | number | string | symbol | bigint | function | array
  deriving Repr, DecidableEq, Lean.ToExpr

inductive View where
  | typeOf | negate | truth
  | constructor | prototype | valueOf | method | toString | toLocaleString
  | hasOwn (k : Key)
  | lookup (k : Key)
  | invoke
  | inherits (proto : Brand)
  | instanceOf (ctor : Brand)
  | stringify
  deriving Repr, Lean.ToExpr

inductive Binary where
  | strict | loose | plus | times | and
  deriving Repr, Lean.ToExpr

inductive Term where
  | literal (value : V)
  | binding (x : String)
  | global (ctor : Brand)
  | unboundType (x : String)
  | symbol
  | lambda (name : Option String) (result : V)
  | object (fields : List (Key × V))
  | array (elements : List V)
  | construct (mode : Boxing.Mode) (input : Term) (extra : List V)
  | sequence (first : V) (rest : List V)
  | inspect (op : View) (arg : Term)
  | combine (op : Binary) (left right : Term)
  deriving Repr, Lean.ToExpr

inductive Command where
  | declaration (x : String) (initializer : Option Term)
  | function (x : String) (returns : V)
  | push (x : String) (element : V)
  | same (positive : Bool) (lhs rhs : Term)
  | assert (term : Term)
  | throws (input : Term)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .same .. | .assert .. | .throws .. => true
  | _ => false
end JsProof.Test262.ObjectBox
