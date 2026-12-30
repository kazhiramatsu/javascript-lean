import Test262RegExpStickyTableHelper

/-! Literal arguments and immutable object/array expectations. Require
the sticky flag, permit multiline and keep character escapes limited
to the two word-boundary assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpStickyTable
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World getter)
open RegExpCore (AnswerId)
open RegExpExec (lastKey)
open RegExpExecArguments (read Saw saw)
open RegExpMatchReject (put written)
open RegExpSteps (ops)
open RegExpModifier (Source createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open Objects.RegExpContext (CursorWrite cursor_write)

abbrev lexAll := RegExpFlagEntriesScan.lexAll

def pattern : Text → Bool
  | [] => true
  | 92::b::xs => (b == 98 || b == 66) && pattern xs
  | c::xs => (RegExpLiveCursor.simple [c] || [36,40,41,42,43,46,63,94,124].contains c) && pattern xs

def captures : Nat → Reader (List Text)
  | _,.rb :: ts => some ([],ts)
  | k+1,.text s :: .comma :: xs => do
    let (rest,ts) ← captures k xs
    return (s::rest,ts)
  | _+1,.text s :: .rb :: ts => some ([s],ts)
  | _,_ => none

def expected : Reader Expect
  | .word "null" :: ts => some (none,ts)
  | .lc :: .word "lastIndex" :: .colon :: .decimal n :: .comma :: .word "matches" ::
    .colon :: .lb :: xs => do
    let (items,.comma :: .word "index" :: .colon :: .decimal start :: .rc :: ts) ← captures 32 xs
      | none
    guard (n ≤ ArraySearch.limit ∧ start ≤ ArraySearch.limit)
    return (some ⟨n,items,start⟩,ts)
  | _ => none

def table : Nat → Reader (List Expect)
  | _,.rb :: ts => some ([],ts)
  | k+1,xs => do
    let (x,tail) ← expected xs
    match tail with
    | .rb :: ts => some ([x],ts)
    | .comma :: rest => do
      let (more,ts) ← table k rest
      return (x::more,ts)
    | _ => none
  | 0,_ => none

def row (name : String) : Reader Row
  | .word f :: .lp :: .word raw :: .comma :: .text s :: .comma :: .lb :: xs => do
    guard (f = name)
    let x ← RegExpModifier.spelling raw
    guard (pattern x.pattern && (x.code == [121] || x.code == [109,121] || x.code == [121,109]))
    guard ((RegExpModifier.compile x).isSome)
    let (values,.rp :: .semi :: ts) ← table 64 xs | none
    return (⟨⟨x,false⟩,s,values⟩,ts)
  | _ => none

def rows (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let (x,tail) ← row name xs
    return x :: (← rows name fuel tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (name,tail) ← helper (ts.map Lex.Token.kind)
  let calls ← rows name 32 tail
  guard (!calls.isEmpty)
  return ⟨name,calls⟩

end JsProof.Test262.RegExpStickyTable
