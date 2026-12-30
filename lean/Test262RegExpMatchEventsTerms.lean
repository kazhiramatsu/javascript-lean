import Test262RegExpMatchEventsHeader

/-! Accept only a dense list of singleton array proxies and nulls.
Elisions remain available to the lastIndex getter and setter arrays. -/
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
open RegExpSearchTrace (entries messages)

def optionalFlag (name : String) : Reader (Option Bool)
  | .word x::.gt::.word "true"::.semi::ts =>
    if name = x then some (some true,ts)
    else some (none,.word x::.gt::.word "true"::.semi::ts)
  | .word x::.gt::.word "false"::.semi::ts =>
    if name = x then some (some false,ts)
    else some (none,.word x::.gt::.word "false"::.semi::ts)
  | ts => some (none,ts)

def optionalSubject (name : String) : Reader (Option Text)
  | .word x::.gt::.text value::.semi::ts => do
    guard (name = x)
    return (some value,ts)
  | ts => some (none,ts)

def element (factory : String) : Reader (Option Text)
  | .word "null"::xs => some (none,xs)
  | .word f::.lp::.lb::.text s::.rb::.rp::xs => do
    guard (factory = f)
    return (some s,xs)
  | _ => none

def items (factory : String) : Nat → Reader (List (Option Text))
  | n+1,ts => do
    let (a,tail) ← element factory ts
    match tail with
    | .rb::.semi::xs | .comma::.rb::.semi::xs => return ([a],xs)
    | .comma::xs =>
      let (rest,xs) ← items factory n xs
      return (a::rest,xs)
    | _ => none
  | _,_ => none

def data (p : Header) : Reader Data
  | .word name::.lp::.rp::.semi::ts => do
    guard (name = p.names.reset)
    let (g,ts) ← optionalFlag p.globalVar ts
    let (u,ts) ← optionalFlag p.unicodeVar ts
    let (s,.word a::.gt::.lb::ts) ← optionalSubject p.names.subject ts | none
    let (xs,.word b::.gt::.lb::ts) ← items p.names.factory 8 ts | none
    let (cs,.word c::.gt::.lb::ts) ← entries 8 ts | none
    let (es,ts) ← entries 8 ts
    guard (a = p.names.results ∧ b = p.names.cursors ∧ c = p.names.expected)
    return (⟨g,u,s,xs,cs,es⟩,ts)
  | _ => none

def callSite (p : Header) : Reader String
  | .word answer::.gt::.word "RegExp"::.dot::.word "prototype"::.lb::
    .word "Symbol"::.dot::.word "match"::.rb::.dot::.word "call"::.lp::
    .word r::.comma::.word arg::.rp::.semi::ts => do
    guard (r = p.names.receiver ∧ arg = p.names.subject)
    return (answer,ts)
  | _ => none

def expected (name : String) : Reader (Option Text)
  | .word "assert"::.dot::.word "sameValue"::.lp::.word "JSON"::.dot::.word "stringify"::
    .lp::.word answer::.rp::.comma::.text s::.rp::.semi::ts => do
    guard (name = answer)
    return (some s,ts)
  | .word "assert"::.dot::.word "sameValue"::.lp::.word answer::.comma::.word "null"::
    .rp::.semi::ts => do
    guard (name = answer)
    return (none,ts)
  | _ => none

def observation (p : Header) (ts : Tokens) : Option (Observation × Tokens) := do
  let (mute,ts) ← optionalFlag p.enabled ts
  guard (mute ≠ some true)
  let (encoded,.word "assert"::.dot::.word "sameValue"::.lp::.word log::.comma::
    .text start::ts) ← expected p.names.answer ts | none
  guard (log = p.names.log)
  let (rest,ts) ← messages 24 ts
  return (⟨mute.isSome,encoded,start,rest⟩,ts)

end JsProof.Test262.RegExpMatchEvents
