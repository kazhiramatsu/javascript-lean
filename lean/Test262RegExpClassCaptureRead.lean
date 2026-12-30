import Test262RegExpClassCaptureRun

/-! Require a fresh global binding and nonempty observations on every
assignment. Numeric keys are ordinary array indices. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpClassCapture
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open RegExpLiveCursor (place Placed placed safe)
open RegExpSteps (ops)
open RegExpSetSite (Literal createRx entered Entered)
open RegExpCursor (Method)
open RegExpCore (Code AnswerId)
open RegExpExecArguments (read Saw saw)
open RegExpExec (lastKey)
abbrev lexAll := RegExpArrowScan.lexAll

def expectation : Reader Observation
  | .comma :: .word "null" :: .rp :: .semi :: tail => some (.miss,tail)
  | .dot :: .word "length" :: .comma :: .decimal k :: .rp :: .semi :: tail => do
    guard (k ≤ 9007199254740991)
    return (.size k,tail)
  | .lb :: .decimal i :: .rb :: .comma :: .text s :: .rp :: .semi :: tail => do
    guard (i < Arrays.maxLength)
    return (.slot i s,tail)
  | _ => none

def assertions (name : String) : Nat → Reader (List Observation)
  | 0,_ => none
  | k+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word n :: tail => do
    guard (n = name)
    let (x,rest) ← expectation tail
    let (xs,ts) ← assertions name k rest
    return (x::xs,ts)
  | _+1,ts => some ([],ts)

def row (name : String) : Reader Row
  | .word "var" :: .word n :: .gt :: .word raw :: .dot :: .word "exec" ::
    .lp :: .text s :: .rp :: .semi :: rest => do
    guard (n = name)
    let lit ← RegExpModifier.spelling raw
    guard (lit.pattern.all (fun c => 32 ≤ c && c < 127))
    guard ((compile lit.pattern lit.code).isSome)
    let (xs,ts) ← assertions name 32 rest
    guard (!xs.isEmpty)
    return (⟨⟨lit.pattern,lit.code⟩,s,xs⟩,ts)
  | _ => none

def rows (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let (x,tail) ← row name xs
    return x :: (← rows name fuel tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let xs := ts.map Lex.Token.kind
  let .word "var" :: .word n :: _ := xs | none
  guard (safe ["NaN","Infinity","globalThis"] n)
  return ⟨n,← rows n 64 xs⟩

end JsProof.Test262.RegExpClassCapture
