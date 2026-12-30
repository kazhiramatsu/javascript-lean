import Test262RegExpSearchTraceRun
import Test262RegExpArrowScan

/-! Bind every identifier occurrence in the accessors, trap and inner
function. The index shorthand is significant. Formal names may vary,
but cannot shadow a captured binding. -/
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
open RegExpCartesian (distinct)

def vars : Reader Names
  | .word "var"::.word n::.semi::.word "var"::.word log::.semi::
    .word "var"::.word subject::.semi::.word "var"::.word results::.semi::
    .word "var"::.word cursors::.semi::.word "var"::.word expected::.semi::ts =>
    some (⟨n,log,subject,results,cursors,expected,"","","",""⟩,ts)
  | _ => none

def proxyBody (log : String) : Reader (String × Text × Text)
  | .word "function"::.word build::.lp::.word "index"::.rp::.lc::
    .word "return"::.word "new"::.word "Proxy"::.lp::.lc::.word "index"::.rc::.comma::
    .lc::.word "get"::.lp::.word that::.comma::.word name::.rp::.lc::
    .word l::.word "+="::.text left::.sign false::.word k::.sign false::.text right::.semi::
    .word "return"::.word t::.lb::.word j::.rb::.semi::.rc::.rc::.rp::.semi::.rc::ts => do
    guard (l = log ∧ k = name ∧ t = that ∧ j = name)
    guard (distinct ["Proxy",log] ["index",that,name])
    return ((build,left,right),ts)
  | _ => none

def accessors (n : Names) : Reader (String × Text × Text)
  | .word "var"::.word r::.gt::.lc::.word "get"::.word "lastIndex"::.lp::.rp::.lc::
    .word a::.word "+="::.text label::.semi::
    .word "return"::.word x::.lb::.word i::.rb::.semi::.rc::.comma::
    .word "set"::.word "lastIndex"::.lp::.word arg::.rp::.lc::
    .word b::.word "+="::.text label2::.semi::
    .word "assert"::.dot::.word "sameValue"::.lp::.word y::.comma::
    .word z::.lb::.word j::.rb::.rp::.semi::.rc::.comma::ts => do
    guard (a = n.log ∧ x = n.cursors ∧ i = n.counter ∧ b = n.log ∧
      y = arg ∧ z = n.expected ∧ j = n.counter)
    guard (RegExpSymbolCall.fresh n.vars arg)
    return ((r,label,label2),ts)
  | _ => none

def execBody (n : Names) : Reader (Text × Text)
  | .word "get"::.word "exec"::.lp::.rp::.lc::
    .word a::.word "+="::.text label::.semi::
    .word "return"::.word "function"::.lp::.word arg::.rp::.lc::
    .word b::.word "+="::.text label2::.semi::
    .word "assert"::.dot::.word "sameValue"::.lp::.word x::.comma::.word y::.rp::.semi::
    .word "return"::.word results::.lb::.word i::.question::.rb::.semi::.rc::.semi::.rc::ts => do
    guard (a = n.log ∧ b = n.log ∧ x = arg ∧ y = n.subject ∧
      results = n.results ∧ i = n.counter)
    guard (RegExpSymbolCall.fresh n.vars arg)
    return ((label,label2),ts)
  | _ => none

def resetBody (n : Names) : Reader (String × Text)
  | .word "function"::.word name::.lp::.rp::.lc::
    .word i::.gt::.decimal 0::.semi::.word l::.gt::.text []::.semi::
    .word t::.gt::.text subject::.semi::.rc::ts => do
    guard (i = n.counter ∧ l = n.log ∧ t = n.subject)
    return ((name,subject),ts)
  | _ => none

def closeObject : Reader Unit
  | .rc::.semi::ts | .comma::.rc::.semi::ts => some ((),ts)
  | _ => none

def header (ts : Tokens) : Option (Header × Tokens) := do
  let (n,ts) ← vars ts
  let ((build,a,b),ts) ← proxyBody n.log ts
  let ((rx,g,s),ts) ← accessors n ts
  let ((getE,callE),ts) ← execBody n ts
  let (_,ts) ← closeObject ts
  let ((start,subject),ts) ← resetBody n ts
  let names := {n with factory := build, receiver := rx, reset := start}
  return (⟨names,subject,a,b,g,s,getE,callE⟩,ts)

end JsProof.Test262.RegExpSearchTrace
