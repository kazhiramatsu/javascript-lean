import ObjectRegExpMatchLensRun
import Test262RegExpSearchTrace
import Test262RegExpSymbolSplit

/-! Separate the literal data and callback bodies from the later
observations. Each row starts from the preceding Script state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

structure Header where
  core : RegExpSearchTrace.Header
  globalVar : String
  unicodeVar : String
  enabled : String
  getFlags : Text
  getGlobal : Text
  getUnicode : Text
  deriving Lean.ToExpr

def Header.names (p : Header) := p.core.names
def Header.vars (p : Header) :=
  let n := p.names
  [n.counter,n.log,n.subject,p.globalVar,p.unicodeVar,p.enabled,n.results,
    n.cursors,n.expected,n.receiver,n.answer]

structure Data where
  globalVar : Option Bool
  unicodeVar : Option Bool
  subject : Option Text
  results : List (Option Text)
  cursors : List (Option Number)
  expected : List (Option Number)
  deriving Lean.ToExpr

structure Observation where
  mute : Bool
  encoded : Option Text
  start : Text
  rest : List Text
  deriving Lean.ToExpr

structure Row where
  inputs : Data
  observe : Observation
  deriving Lean.ToExpr

structure Program where
  header : Header
  rows : List Row
  deriving Lean.ToExpr

structure Site where
  receiver : ObjectId
  subject : Text
  results : ObjectId
  bases : List ObjectId
  cursors : ObjectId
  expected : ObjectId
  deriving Lean.ToExpr

def flag (b : Bool) := Objects.Value.primitive (.flag b)
def here (n : String) (i : ObjectId) := binding n (.object i)

end JsProof.Test262.RegExpMatchEvents
