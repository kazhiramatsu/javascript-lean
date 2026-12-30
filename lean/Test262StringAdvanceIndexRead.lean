import Test262StringAdvanceIndexRun

/-! Closed String receivers, complete Unicode literals and primitive observations only. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.StringAdvanceIndex
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpTemplate (text)
open RegExpCore (Code Pattern)
open RegExpProtocol (Instance)
open StringProtocolOverride (protocol site)
open StringNormalArgument (method found)
open Objects.Strings
open RegExpSetSite (Literal Entered createRx entered)

abbrev lexAll := RegExpUnicodeScan.lexAll

def argument (name : String) : Reader Method
  | .rp::.comma::ts => match name with
    | "match" => some (.matching,ts)
    | "split" => some (.split,ts)
    | _ => none
  | .comma::.text r::.rp::.comma::ts =>
    if name = "replace" then some (.replace r,ts) else none
  | _ => none

def elements : Nat → Reader (List Text)
  | n+1,.text x::.comma::ts => do
    let (xs,t) ← elements n ts
    return (x::xs,t)
  | _+1,.text x::.rb::ts => some ([x],ts)
  | _,_ => none

def expected (name : String) (m : Method) : Reader Expected
  | .text s::.rp::.semi::ts => match m with
    | .replace _ => if name = "sameValue" then some (.scalar s,ts) else none
    | _ => none
  | .lb::ts => do
    guard (name = "compareArray")
    match m with
    | .replace _ => none
    | _ => match ts with
      | .rb::.rp::.semi::tail => some (.array [],tail)
      | _ => do
        let (xs,.rp::.semi::tail) ← elements 128 ts | none
        return (.array xs,tail)
  | _ => none

def statement : Reader Row
  | .word "assert"::.dot::.word name::.lp::.text subject::.dot::.word fn::.lp::.word raw::ts => do
    let src := Assignments.ascii raw
    let x ← delimit src
    let p ← compile x.pattern x.flags
    let (action,t) ← argument fn ts
    guard (RegExpUnicode.allowed p subject && action.allowed)
    let (value,tail) ← expected name action t
    return (⟨action,subject,src,value⟩,tail)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (q,t) ← statement ts
    return q::(← rows n t)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty && RegExpArrowScan.permitted ts)
  rows 48 (ts.map Lex.Token.kind)

end JsProof.Test262.StringAdvanceIndex
