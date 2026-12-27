import ObjectInvoke
import ObjectTagBound
import Test262ObjectBox
import Test262PropertyHelper
import ObjectDefineProperty

/-!
Scripts that either call the inherited locale method or check its own
metadata. Strictness affects the this binding inside callbacks and is
carried separately from the parsed program.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ObjectBox.lexAll

inductive Receiver where
  | base | blank | boolean (b : Bool) | explicit (v : V)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | literal (v : V)
  | slot (name : String)
  | call (locale : Bool) (receiver : Receiver)
  | kind
  | length
  | prototype
  deriving Repr, Lean.ToExpr

inductive Patch where
  | method | getter (localName : String) | primitive (v : V)
  deriving Repr, Lean.ToExpr

inductive Probe where
  | own | enumerable | remove
  deriving Repr, Lean.ToExpr

inductive Command where
  | update (p : Patch)
  | same (x y : Expr)
  | throws (r : Receiver)
  | check (positive : Bool) (query : Probe)
  | save (x : String)
  | loop (x : String)
  | verify (result : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

def Expr.reads : Expr → Bool
  | .literal _ | .slot _ => false
  | _ => true

def Command.observes : Command → Bool
  | .update .. | .save .. | .loop .. => false
  | .same x y => x.reads || y.reads
  | _ => true

def Command.helper : Command → Bool
  | .verify _ => true
  | _ => false

def binding (x : String) := Realm.scriptIdentifier x && x != "isConstructor" && x != "allowProxyTraps"
end JsProof.Test262.ObjectLocale
