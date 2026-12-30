import Test262RegExpPointReferenceRun

/-! A full table of assertions on exec calls. No variables, holes,
callbacks, alternate methods, free suffixes or computed code. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpPointReference
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern AnswerId)
open Objects.RegExpContext (Term)
open Objects.RegExpLink (Piece Linked link link_iff)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpSteps (ops)
abbrev lexAll := RegExpTemplateScan.lexAll

def elements : Nat → Reader (List Text)
  | n+1,.text x::.comma::ts => do
    let (xs,t) ← elements n ts
    return (x::xs,t)
  | _+1,.text x::.rb::ts => some ([x],ts)
  | _,_ => none

def after (method : String) : Reader (Option (List Text))
  | .word "null"::.rp::.semi::ts =>
      if method = "sameValue" then some (none,ts) else none
  | .lb::ts => do
    guard (method = "compareArray")
    let (xs,.rp::.semi::t) ← elements 65 ts | none
    return (some xs,t)
  | _ => none

def statement : Reader Row
  | .word "assert"::.dot::.word method::.lp::.word raw::.dot::.word "exec"::.lp::
    .text arg::.rp::.comma::ts => do
      let s := Assignments.ascii raw
      let x ← RegExpRawUnits.delimit s
      let p ← compile x.pattern x.flags
      guard (language.accepts p arg)
      let (expected,t) ← after method ts
      return (⟨s,arg,expected⟩,t)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (x,t) ← statement ts
    return x::(← rows n t)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty && RegExpArrowScan.permitted ts)
  rows 128 (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpPointReference
