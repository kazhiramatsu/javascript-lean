import Test262RegExpCartesian
import Test262StringNormalArgumentRealm
import ObjectStringDispatchLaws

/-! Keep the actual arguments, the checks in the installed method
and the outer observations in separate data structures. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)

def protocol : RegExpProtocol.Kind → Protocol.Method
  | .matches => .matching
  | .search => .search
  | .replace => .replace
  | .split => .split

theorem symbol (k : RegExpProtocol.Kind) :
    Key.symbol (StringEdition.symbol (protocol k).hook) = k.key := by cases k <;> rfl

theorem method_name (k : RegExpProtocol.Kind) :
    StringEdition.methodName (protocol k) = k.symbol.name := by cases k <;> rfl

inductive Atom where
  | units (s : Text)
  | nat (n : Nat)
  deriving Lean.ToExpr

def Atom.value : Atom → Objects.Value
  | .units s => text s
  | .nat n => number n

inductive Return where
  | atom (x : Atom)
  | array (items : List Text)
  deriving Lean.ToExpr

structure Body where
  checks : List Atom
  result : Return
  deriving Lean.ToExpr

structure Compare where
  separator : Option Text
  expected : Atom
  count : Nat
  deriving Lean.ToExpr

structure Action where
  subject : Text
  extra : Objects.Value
  observe : Compare
  deriving Lean.ToExpr

structure Case where
  body : Body
  action : Action
  deriving Lean.ToExpr

structure Follow where
  saved : Option String
  pattern : Text
  round : Case
  deriving Lean.ToExpr

structure Program where
  counter : String
  target : String
  kind : RegExpProtocol.Kind
  first : Case
  second : Option Follow
  deriving Lean.ToExpr

def Program.names (p : Program) :=
  [p.counter,p.target] ++ (p.second.bind (·.saved)).toList

end JsProof.Test262.StringProtocolOverride
