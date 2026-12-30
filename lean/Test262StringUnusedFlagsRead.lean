import Test262StringUnusedFlagsRun

/-! Only string literals in the calls. One or more extra argument
expressions, and at least one SameValue observation per call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringUnusedFlags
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
open StringNormalArgument (method found)
open RegExpTemplate (Frame library)
open StringProtocolOverride (site missing)

abbrev lexAll := RegExpArrowScan.lexAll

def expression : Reader Input
  | .word "match"::.lp::.text q::ts => some (.regex false q,ts)
  | .word "search"::.lp::.text q::ts => some (.regex true q,ts)
  | .word "replace"::.lp::.text q::.comma::.text r::ts => some (.replace q r,ts)
  | _ => none

def extras : Nat → Reader (List Text)
  | _,.rp::.semi::ts => some ([],ts)
  | n+1,.comma::.text s::ts => do
    let (xs,tail) ← extras n ts
    return (s::xs,tail)
  | _,_ => none

def field : Reader (Option Key)
  | .dot::.word "index"::ts => some (some (key "index"),ts)
  | .dot::.word "length"::ts => some (some (key "length"),ts)
  | .lb::.decimal 0::.rb::ts => some (some (key "0"),ts)
  | ts => some (none,ts)

def expected : Reader Values.Datum
  | .word "null"::ts => some (.null,ts)
  | .text s::ts => some (.text s,ts)
  | .decimal n::ts => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),ts)
  | .sign true::.decimal 1::ts => some (.number (.ofInt (-1)),ts)
  | _ => none

def observations (name : String) : Nat → Reader (List Expect)
  | n+1,.word "assert"::.dot::.word "sameValue"::.lp::.word bindingName::ts => do
    guard (name = bindingName)
    let (k,.comma::ts) ← field ts | none
    let (v,.rp::.semi::ts) ← expected ts | none
    let (xs,tail) ← observations name n ts
    return (⟨k,v⟩::xs,tail)
  | _,ts => some ([],ts)

def rows (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | n+1,.word dst::.gt::.text s::.dot::ts => do
    guard (dst = name)
    let (a,ts) ← expression ts
    let valid : Bool := match a with | .regex _ q => RegExpLiveCursor.simple q | _ => true
    guard valid
    let (extra,ts) ← extras 10 ts
    let (xs,ts) ← observations name 8 ts
    guard (!extra.isEmpty && !xs.isEmpty)
    return ⟨s,a,extra,xs⟩ :: (← rows name n ts)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var"::.word code::.gt::.decimal n::.semi::
    .word "var"::.word info::.gt::.text label::.semi::.word "var"::.word dst::xs :=
      ts.map Lex.Token.kind | none
  guard (n ≤ 9007199254740991)
  guard (RegExpCartesian.distinct ["$262","Test262Error"] [code,info,dst])
  let program ← rows dst 12 (.word dst::xs)
  return ⟨code,n,info,label,dst,program⟩

end JsProof.Test262.StringUnusedFlags
