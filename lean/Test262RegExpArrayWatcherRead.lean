import Test262RegExpArrayWatcherRun
import Test262RegExpCartesian

/-! The flag referenced in the setter must be the same outer var.
The getter parameter is deliberately unused. Only the global dot
literal and indexed descriptor access on a fresh empty array are read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpArrayWatcher
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (flagValue number declare declared)
open RegExpStrictReset (Method protocol objectId fetch FoundHook fetched)
open RegExpExecArguments (read Saw saw)

abbrev lexAll := RegExpArrowScan.lexAll

def flag : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def declarations : Reader Setup
  | .word "var"::.word f::.gt::.word b::.semi::
    .word "function"::.word s::.lp::.word arg::.rp::.lc::
    .word flagName::.gt::.word c::.semi::.rc::
    .word "function"::.word g::.lp::.word ignored::.rp::.lc::
    .word "return"::.text msg::.semi::.rc::ts => do
    guard (flagName = f ∧ RegExpSymbolCall.fresh [f] arg ∧ RegExpSymbolCall.fresh [] ignored)
    return (⟨⟨f,s,g,"",""⟩,← flag b,← flag c,msg,0⟩,ts)
  | _ => none

def definition (n : Names) : Reader Nat
  | .word "Object"::.dot::.word "defineProperty"::.lp::.word "Array"::.dot::.word "prototype"::
    .comma::.decimal i::.comma::.lc::.word "get"::.colon::.word g::.comma::
    .word "set"::.colon::.word s::.rc::.rp::.semi::ts => do
    guard (i < Arrays.maxLength ∧ g = n.getter ∧ s = n.setter)
    return (i,ts)
  | _ => none

def flagCheck (f : String) : Reader Bool
  | .word "assert"::.dot::.word "sameValue"::.lp::.word x::.comma::.word b::.rp::.semi::ts => do
    guard (x = f)
    return (← flag b,ts)
  | _ => none

def invocation : Reader (String × Text)
  | .word "var"::.word r::.gt::.text s::.dot::.word "match"::.lp::.word "/./g"::.rp::.semi::ts =>
    some ((r,s),ts)
  | _ => none

def lengthCheck (n : String) : Reader Nat
  | .word "assert"::.dot::.word "sameValue"::.lp::.word name::.dot::.word "length"::
    .comma::.decimal k::.rp::.semi::ts => do
    guard (name = n ∧ k ≤ Arrays.maxLength)
    return (k,ts)
  | _ => none

def elements (n : String) : Nat → Reader (List Row)
  | _,.word "var" :: ts => some ([],ts)
  | k+1,.word "assert"::.dot::.word "sameValue"::.lp::.word name::.lb::.decimal i::.rb::
    .comma::.text data::.rp::.semi::ts => do
    guard (name = n ∧ i < Arrays.maxLength)
    let (rows,t) ← elements n k ts
    return (⟨i,data⟩::rows,t)
  | _,_ => none

def description (k : Nat) : Reader String
  | .word d::.gt::.word "Object"::.dot::.word "getOwnPropertyDescriptor"::.lp::
    .word "Array"::.dot::.word "prototype"::.comma::.decimal i::.rp::.semi::ts => do
    guard (i = k)
    return (d,ts)
  | _ => none

def reference (n k : String) : Reader String
  | .word "assert"::.dot::.word "sameValue"::.lp::.word v::.dot::.word attr::.comma::
    .word x::.rp::.semi::ts => do
    guard (v = n ∧ attr = k)
    return (x,ts)
  | _ => none

def emptyCheck (k : Nat) : Reader Text
  | .word "assert"::.dot::.word "sameValue"::.lp::.lb::.rb::.lb::.decimal i::.rb::.comma::
    .text s::.rp::.semi::ts => do
    guard (i = k)
    return (s,ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (p,xs) ← declarations (ts.map Lex.Token.kind)
  let (index,xs) ← definition p.names xs
  let (first,xs) ← flagCheck p.names.flag xs
  let ((answer,subject),xs) ← invocation xs
  let (second,xs) ← flagCheck p.names.flag xs
  let (size,xs) ← lengthCheck answer xs
  let (rows,xs) ← elements answer 10 xs
  let (desc,xs) ← description index xs
  let names := {p.names with answer,desc}
  guard (RegExpCartesian.distinct [] (names.getter::names.setter::names.vars))
  let (g,xs) ← reference desc "get" xs
  let (s,xs) ← reference desc "set" xs
  guard (g = names.getter ∧ s = names.setter)
  let (en,xs) ← reference desc "enumerable" xs
  let (cf,xs) ← reference desc "configurable" xs
  let (extra,xs) ← emptyCheck index xs
  let (last,[]) ← flagCheck names.flag xs | none
  return ⟨{p with names,index},first,subject,second,size,rows,← flag en,← flag cf,extra,last⟩

end JsProof.Test262.RegExpArrayWatcher
