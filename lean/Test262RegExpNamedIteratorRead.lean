import Test262RegExpNamedIteratorTerms

/-! A nonempty list of complete helper calls, with dense arrays of
text or undefined values and an optional final comma at either depth. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open TypedArrayBrands (Reader Tokens)

def table : Nat → Reader Expected
  | _,.rb :: ts => some ([],ts)
  | n+1,.lb :: ts => do
    let (xs,tail) ← RegExpTextSeparator.Parser.elements 64 ts
    match tail with
    | .comma :: rest => do
      let (ys,last) ← table n rest
      return (xs :: ys,last)
    | .rb :: rest => some ([xs],rest)
    | _ => none
  | _,_ => none

def row (f : String) : Reader Row
  | .word call :: .lp :: .text s :: .dot :: .word "matchAll" :: .lp ::
      .word raw :: .rp :: .comma :: .lb :: ts => do
    guard (call == f)
    let p ← pattern raw
    let (expected,.rp :: .semi :: rest) ← table 64 ts | none
    return (⟨s,p,expected⟩,rest)
  | _ => none

def rows (f : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (r,tail) ← row f ts
    return r :: (← rows f n tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (n,tail) ← header (ts.map Lex.Token.kind)
  let rs ← rows n.helper 32 tail
  guard (!rs.isEmpty)
  return ⟨n,rs⟩

abbrev lexAll := RegExpArrowScan.lexAll

end JsProof.Test262.RegExpNamedIterator
