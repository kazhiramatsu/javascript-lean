import Test262RegExpTestCursorRun

/-! Closed non-Unicode regular expressions. Restrict the alphabet
to literal alphanumerics, grouping, alternation, dot and quantifiers.
RegExpModifier.compile checks the whole grammar before allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTestCursor
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open RegExpLiveCursor (place Placed placed safe)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open RegExpExecArguments (read Saw saw)
open RegExpExec (lastKey)
abbrev lexAll := RegExpArrowScan.lexAll

def unitAllowed (n : Nat) := RegExpLiveCursor.simple [n] || [40,41,42,43,46,63,124].contains n

def row (name : String) : Reader Row
  | .word n :: .gt :: .word raw :: .semi :: .word self :: .dot :: .word "test" :: .lp ::
    .text s :: .rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word r :: .dot :: .word "lastIndex" :: .comma :: .decimal expected :: .rp :: .semi :: ts => do
    guard (n = name ∧ self = name ∧ r = name ∧ expected ≤ 9007199254740991)
    let p ← RegExpModifier.spelling raw
    guard (p.pattern.all unitAllowed && (p.code == [103] || p.code == [121] ||
      p.code == [103,121] || p.code == [121,103]))
    return (⟨⟨p,false⟩,s,expected⟩,ts)
  | _ => none

def rows (name : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let (x,tail) ← row name xs
    return x :: (← rows name fuel tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var" :: .word n :: ts := ts.map Lex.Token.kind | none
  guard (safe ["NaN","Infinity"] n)
  return ⟨n,← rows n 64 (.word n :: ts)⟩

end JsProof.Test262.RegExpTestCursor
