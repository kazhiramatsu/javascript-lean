import ObjectLegacyAccessorProxy
import ObjectCreate
import Test262ObjectLineage
import Test262DescriptorOperations
import ObjectExoticPrimitive
import Test262PropertyHelper

/-!
Normative Optional legacy accessors on a realm that supplies all four
methods. Keep the receiver, property-key value and candidate accessor as
separate operands, with a dedicated production for the unbound call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Side Method)
abbrev Tokens := Runtime.Tokens
def lexAll := ObjectBox.lexAll

def methods : List Method :=
  [.define .getter,.define .setter,.lookup .getter,.lookup .setter]

def identify (x : String) := methods.find? fun m => m.name == x

inductive Function where
  | noop | thrower | increment (dest : String)
  deriving Repr, Lean.ToExpr

inductive Trap where
  | define | own | parent
  deriving Repr, Lean.ToExpr

def Trap.name : Trap → String
  | .define => "defineProperty"
  | .own => "getOwnPropertyDescriptor"
  | .parent => "getPrototypeOf"

inductive Expr where
  | literal (v : V)
  | slot (x : String)
  | intrinsic (m : Method)
  | symbol (description : Text)
  | function (body : Function)
  | empty
  | put (prior : Expr) (k : Key) (value : Expr)
  | proxy (target : Expr) (trap : Trap) (fn : Expr)
  | define (base : Expr) (k : Key) (attrs : Expr)
  | prevent (base : Expr)
  | create (proto : Expr) (props : Option Expr)
  | snapshot (base : Expr) (k : Key)
  | lookup (base : String) (k : Key)
  | typeof (arg : Expr)
  deriving Repr, Lean.ToExpr

inductive Callee where
  | member (base : String) (method : Method)
  | explicit (binding : String) (receiver : V)
  deriving Repr, Lean.ToExpr

structure Call where
  callee : Callee
  property : Expr
  argument : Option Expr
  deriving Repr, Lean.ToExpr

inductive Term where
  | expr (v : Expr)
  | invoke (action : Call)
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (x : String) (init : Option Term)
  | assign (dest : Option String) (value : Term)
  | same (lhs rhs : Term)
  | throws (testError : Bool) (action : Call)
  | verify (base : String) (k : Key) (expected : List (Key × V))
  deriving Repr, Lean.ToExpr

inductive Subject where
  | method (m : Method)
  | prototype
  deriving Repr, Lean.ToExpr

structure Metadata where
  base : Subject
  k : Key
  expected : List (Key × V)
  deriving Repr, Lean.ToExpr

inductive Program where
  | script (cmds : List Command)
  | metadata (request : Metadata)
  deriving Repr, Lean.ToExpr

def binding (x : String) : Bool := (identify x).isSome ||
  (Realm.scriptIdentifier x && x != "allowProxyTraps" && x != "isConstructor")

def userField (k : Key) : Bool :=
  ["get","set","enumerable","configurable","value","writable","toString","target","existing",
    "attr","stringAcsr","a","b","x","y","brand new","undefined","null"].any fun x => decide (k = key x)

def safeRead (k : Key) : Bool :=
  ["get","set","value","writable","enumerable","configurable"].any (fun x => decide (k = key x))

end JsProof.Test262.LegacyAccessors
