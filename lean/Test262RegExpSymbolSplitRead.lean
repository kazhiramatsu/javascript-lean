import Test262RegExpSymbolSplitCuts
import Test262RegExpSymbolSplitScan

/-! A finite, direct @@split call per row. Only ordinary literals
and simple separators. A supplied numeric limit must be exact. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpSymbolSplit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open RegExpSymbolCall (Header binding prepare Prepared prepared encodePath)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpModifier (Source createRx entered Entered)
open RegExpContext (Literal)
open RegExpTemplate (text)
open RegExpSymbolCall (introBlock receiver)

abbrev lexAll := RegExpSymbolSplitScan.lexAll

def args : Reader (Text × Option Nat)
  | .lp :: .text s :: .rp :: .semi :: ts => some ((s,none),ts)
  | .lp :: .text s :: .comma :: .decimal n :: .rp :: .semi :: ts => do
    guard (n ≤ ArraySearch.limit)
    return ((s,some n),ts)
  | _ => none

def observation (n : String) : Reader Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "JSON" :: .dot ::
    .word "stringify" :: .lp :: .word x :: .rp :: .comma :: .text expected :: .rp ::
    .semi :: ts => do
    guard (n = x)
    return (expected,ts)
  | _ => none

def row (b : Header) (raw : String) (ts : Tokens) : Option (Row × Tokens) := do
  let literal ← RegExpModifier.spelling raw
  guard (RegExpLiveCursor.simple literal.pattern)
  guard (literal.code = [] ∨ literal.code = [103] ∨ literal.code = [105] ∨
    literal.code = [103,105] ∨ literal.code = [105,103])
  let ((s,bound),ts) ← args ts
  let (expected,tail) ← observation b.names.answer ts
  return (⟨⟨literal,false⟩,s,bound,expected⟩,tail)

def rows (b : Header) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let ((rx,ans,raw),ts) ← receiver .split false xs
    guard (rx = b.names.rx ∧ ans = b.names.answer)
    let (x,tail) ← row b raw ts
    return x :: (← rows b fuel tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (intro,ts) ← introBlock (ts.map Lex.Token.kind)
  guard (intro.kind = .split)
  let ((rx,ans,raw),ts) ← receiver .split true ts
  let b ← intro.complete rx ans
  let (x,ts) ← row b raw ts
  return ⟨b,x::(← rows b 32 ts)⟩

end JsProof.Test262.RegExpSymbolSplit
