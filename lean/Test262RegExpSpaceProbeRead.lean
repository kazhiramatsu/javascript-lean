import Test262RegExpSpaceProbeRun

/-! A single fromCodePoint initializer, followed by strict comparisons
to null on the exact variable. Reject invalid numeric arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpSpaceProbe
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpLiveCursor (place Placed placed safe)
open RegExpSteps (ops)
open RegExpSetSite (Literal createRx entered Entered)
open RegExpClassCapture (invoke invoked Invoked)
open RegExpCore (Class AnswerId)

abbrev lexAll := RegExpArrowScan.lexAll

def argumentsList : Nat → Reader (List Nat)
  | _,.rp :: ts => some ([],ts)
  | k+1,.decimal n :: .comma :: tail => do
    guard (n < 0x110000)
    let (ns,xs) ← argumentsList k tail
    return (n::ns,xs)
  | _+1,.decimal n :: .rp :: ts => do
    guard (n < 0x110000)
    return ([n],ts)
  | _,_ => none

def comparison : Lex.Kind → Option Bool
  | .word "!==" => some true
  | .equal true false => some false
  | _ => none

def result : Lex.Kind → Option Bool
  | .word "true" => some true
  | .word "false" => some false
  | _ => none

def row (name : String) : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word raw :: .dot ::
    .word "exec" :: .lp :: .word n :: .rp :: op :: .word "null" :: .comma ::
    expected :: .rp :: .semi :: ts => do
    guard (n = name)
    let x ← RegExpModifier.spelling raw
    guard ((compile x.pattern x.code).isSome)
    return (⟨⟨x.pattern,x.code⟩,← comparison op,← result expected⟩,ts)
  | _ => none

def rows (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let (x,tail) ← row name xs
    return x :: (← rows name fuel tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var" :: .word n :: .gt :: .word "String" :: .dot :: .word "fromCodePoint" ::
    .lp :: rest := ts.map Lex.Token.kind | none
  guard (safe ["NaN","Infinity","globalThis"] n)
  let (args,.semi :: tail) ← argumentsList 64 rest | none
  return ⟨n,args,← rows n 64 tail⟩

end JsProof.Test262.RegExpSpaceProbe
