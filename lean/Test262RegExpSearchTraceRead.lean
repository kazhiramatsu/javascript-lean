import Test262RegExpSearchTraceHeader

/-! Consume the entire script, including the optional elisions in
both arrays, initial var binding, later assignment and all assertions. -/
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

abbrev lexAll := RegExpArrowScan.lexAll

def signed : Reader Number
  | .sign true::.decimal n::ts => do return (← Decimal.ofParts true n 0,ts)
  | .decimal n::ts => do return (← Decimal.ofParts false n 0,ts)
  | _ => none

def entries : Nat → Reader (List (Option Number))
  | _,.rb::.semi::ts => some ([],ts)
  | n+1,.comma::xs => do
    let (tail,ts) ← entries n xs
    return (none::tail,ts)
  | n+1,xs => do
    let (value,ys) ← signed xs
    match ys with
    | .rb::.semi::ts => return ([some value],ts)
    | .comma::more =>
      let (tail,ts) ← entries n more
      return (some value::tail,ts)
    | _ => none
  | _,_ => none

def indexArg (factory : String) : Reader (Option Number)
  | .word "null"::.rb::.semi::ts => some (none,ts)
  | .word p::.lp::xs => do
    guard (factory = p)
    let (x,.rp::.rb::.semi::ts) ← signed xs | none
    return (some x,ts)
  | _ => none

def spec (n : Names) : Reader Data
  | .word r::.lp::.rp::.semi::.word a::.gt::.lb::xs => do
    guard (r = n.reset ∧ a = n.results)
    let (x,.word b::.gt::.lb::xs) ← indexArg n.factory xs | none
    let (cursors,.word c::.gt::.lb::xs) ← entries 8 xs | none
    guard (b = n.cursors ∧ c = n.expected)
    let (expected,ts) ← entries 8 xs
    return (⟨x,cursors,expected⟩,ts)
  | _ => none

def callSite (n : Names) : Reader String
  | .word answer::.gt::.word "RegExp"::.dot::.word "prototype"::.lb::
    .word "Symbol"::.dot::.word "search"::.rb::.dot::.word "call"::.lp::
    .word r::.comma::.word arg::.rp::.semi::ts => do
    guard (r = n.receiver ∧ arg = n.subject)
    return (answer,ts)
  | _ => none

def messages : Nat → Reader (List Text)
  | _,.rp::.semi::ts => some ([],ts)
  | n+1,.sign false::.text x::xs => do
    let (tail,ts) ← messages n xs
    return (x::tail,ts)
  | _,_ => none

def assertions (n : Names) (data : Data) : Reader Row
  | .word "assert"::.dot::.word "sameValue"::.lp::.word answer::.comma::xs => do
    let (want,.rp::.semi::.word "assert"::.dot::.word "sameValue"::.lp::
        .word log::.comma::.text start::xs) ← signed xs | none
    guard (answer = n.answer ∧ log = n.log)
    let (rest,ts) ← messages 16 xs
    return (⟨data,want,start,rest⟩,ts)
  | _ => none

def remaining (n : Names) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,xs => do
    let (data,xs) ← spec n xs
    let (answer,xs) ← callSite n xs
    guard (n.answer = answer)
    let (row,ts) ← assertions n data xs
    return row :: (← remaining n k ts)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (h,xs) ← header (ts.map Lex.Token.kind)
  let (data,.word "var"::xs) ← spec h.names xs | none
  let (answer,xs) ← callSite h.names xs
  let n := {h.names with answer}
  guard (RegExpCartesian.distinct ["Proxy", "null"] (n.factory::n.reset::n.vars))
  let (row,xs) ← assertions n data xs
  return ⟨{h with names := n},row :: (← remaining n 7 xs)⟩

end JsProof.Test262.RegExpSearchTrace
