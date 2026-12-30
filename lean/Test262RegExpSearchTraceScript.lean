import Test262RegExpCartesian
import ObjectRegExpQueryResult

/-! Stage the assertion literals separately from the callback environment.
Slots contain an elision or a numeric value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpSearchTrace
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpCartesian (loadText loaded)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

structure Names where
  counter : String
  log : String
  subject : String
  results : String
  cursors : String
  expected : String
  factory : String
  receiver : String
  reset : String
  answer : String
  deriving Lean.ToExpr

def Names.vars (n : Names) :=
  [n.counter,n.log,n.subject,n.results,n.cursors,n.expected,n.receiver,n.answer]

structure Header where
  names : Names
  subject : Text
  left : Text
  right : Text
  getIndex : Text
  setIndex : Text
  getExec : Text
  callExec : Text
  deriving Lean.ToExpr

structure Data where
  index : Option Number
  cursors : List (Option Number)
  expected : List (Option Number)
  deriving Lean.ToExpr

structure Row where
  inputs : Data
  answer : Number
  start : Text
  rest : List Text
  deriving Lean.ToExpr

structure Program where
  header : Header
  rows : List Row
  deriving Lean.ToExpr

def numeric (x : Number) := Objects.Value.primitive (.number x)

def plus : Text → List Text → Option Text
  | s,[] => some s
  | s,x::xs => do plus (← ArrayJoin.append s x) xs

inductive Added : Text → List Text → Text → Prop where
  | done : Added s [] s
  | more : ArrayJoin.append s x = some t → Added t xs u → Added s (x::xs) u

theorem added (ok : plus s xs = some t) : Added s xs t := by
  induction xs generalizing s with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨_,first,more⟩ := Assign.bind_some_iff.mp ok
    exact .more first (ih more)

end JsProof.Test262.RegExpSearchTrace
