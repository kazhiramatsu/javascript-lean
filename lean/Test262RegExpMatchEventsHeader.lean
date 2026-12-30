import Test262RegExpMatchEventsRun

/-! Bind each free reference to its own captured Script variable.
Both flag branches contain a literal append. Their local string cannot
shadow the event log or the controlling condition. -/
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
open RegExpCartesian (distinct)
open RegExpSearchTrace (Names execBody closeObject)

structure Captured where
  names : Names
  mode : String
  unicodeVar : String
  enabled : String

def vars : Reader Captured
  | .word "var"::.word n::.semi::.word "var"::.word log::.semi::
    .word "var"::.word subject::.semi::.word "var"::.word mode::.semi::
    .word "var"::.word unicodeVar::.semi::.word "var"::.word enabled::.semi::
    .word "var"::.word results::.semi::.word "var"::.word cursors::.semi::
    .word "var"::.word expected::.semi::ts =>
    some (⟨⟨n,log,subject,results,cursors,expected,"","","",""⟩,mode,unicodeVar,enabled⟩,ts)
  | _ => none

def proxyBody (d : Captured) : Reader (String × Text × Text)
  | .word "function"::.word build::.lp::.word target::.rp::.lc::
    .word "return"::.word "new"::.word "Proxy"::.lp::.word source::.comma::
    .lc::.word "get"::.lp::.word that::.comma::.word name::.rp::.lc::
    .word "if"::.lp::.word active::.rp::.word l::.word "+="::.text left::
    .sign false::.word k::.sign false::.text right::.semi::
    .word "return"::.word t::.lb::.word j::.rb::.semi::.rc::.rc::.rp::.semi::.rc::ts => do
    guard (target = source ∧ active = d.enabled ∧ l = d.names.log ∧
      k = name ∧ t = that ∧ j = name)
    guard (distinct ["Proxy",d.names.log,d.enabled] [target,that,name])
    return ((build,left,right),ts)
  | _ => none

def modeBody (d : Captured) : Reader (String × Text)
  | .word "var"::.word r::.gt::.lc::.word "get"::.word "flags"::.lp::.rp::.lc::
    .word log::.word "+="::.text label::.semi::.word "var"::.word name::.gt::.text []::.semi::
    .word "if"::.lp::.word g::.rp::.word a::.word "+="::.text [103]::.semi::
    .word "if"::.lp::.word u::.rp::.word b::.word "+="::.text [117]::.semi::
    .word "return"::.word c::.semi::.rc::.comma::ts => do
    guard (log = d.names.log ∧ g = d.mode ∧ u = d.unicodeVar ∧ a = name ∧ b = name ∧ c = name)
    guard (RegExpSymbolCall.fresh [log,g,u] name)
    return ((r,label),ts)
  | _ => none

def flagBody (field log : String) : Reader Text
  | .word "get"::.word name::.lp::.rp::.lc::.word l::.word "+="::.text label::xs => do
    guard (name = field ∧ l = log)
    match xs with
    | .rc::.comma::ts | .semi::.rc::.comma::ts => return (label,ts)
    | _ => none
  | _ => none

def cursors (n : Names) : Reader (Text × Text)
  | .word "get"::.word "lastIndex"::.lp::.rp::.lc::
    .word a::.word "+="::.text label::.semi::
    .word "return"::.word x::.lb::.word i::.rb::.semi::.rc::.comma::
    .word "set"::.word "lastIndex"::.lp::.word arg::.rp::.lc::
    .word b::.word "+="::.text label2::.semi::
    .word "assert"::.dot::.word "sameValue"::.lp::.word y::.comma::
    .word z::.lb::.word j::.rb::.rp::.semi::.rc::.comma::ts => do
    guard (a = n.log ∧ x = n.cursors ∧ i = n.counter ∧ b = n.log ∧
      y = arg ∧ z = n.expected ∧ j = n.counter)
    guard (RegExpSymbolCall.fresh n.vars arg)
    return ((label,label2),ts)
  | _ => none

def resetBody (d : Captured) : Reader (String × Text)
  | .word "function"::.word name::.lp::.rp::.lc::
    .word i::.gt::.decimal 0::.semi::.word l::.gt::.text []::.semi::
    .word t::.gt::.text subject::.semi::.word g::.gt::.word "true"::.semi::
    .word u::.gt::.word "false"::.semi::.word active::.gt::.word "true"::.semi::.rc::ts => do
    guard (i = d.names.counter ∧ l = d.names.log ∧ t = d.names.subject ∧
      g = d.mode ∧ u = d.unicodeVar ∧ active = d.enabled)
    return ((name,subject),ts)
  | _ => none

def header (ts : Tokens) : Option (Header × Tokens) := do
  let (d,ts) ← vars ts
  let ((build,a,b),ts) ← proxyBody d ts
  let ((r,flagLabel),ts) ← modeBody d ts
  let (g,ts) ← flagBody "global" d.names.log ts
  let (u,ts) ← flagBody "unicode" d.names.log ts
  let ((getI,setI),ts) ← cursors d.names ts
  let ((getE,callE),ts) ← execBody d.names ts
  let (_,ts) ← closeObject ts
  let ((start,subject),ts) ← resetBody d ts
  let names := {d.names with factory := build, receiver := r, reset := start}
  let core := RegExpSearchTrace.Header.mk names subject a b getI setI getE callE
  return (⟨core,d.mode,d.unicodeVar,d.enabled,flagLabel,g,u⟩,ts)

end JsProof.Test262.RegExpMatchEvents
