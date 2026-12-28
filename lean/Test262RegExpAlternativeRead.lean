import Test262RegExpAlternativeRun

/-! Literals reuse exactly the pattern and flag grammar of dynamic
construction. Search observations are small decimal indices or -1.
All tested replacements and their expected results are string literals. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAlternative
abbrev lexAll := RegExpUnicodeScan.lexAll

def literal (raw : String) : Option Literal := do
  let '/' :: body := bytes raw | none
  let s := (body.takeWhile (· != '/')).map Char.toNat
  let '/' :: fs := body.dropWhile (· != '/') | none
  let f := fs.map Char.toNat
  guard (RegExpLabel.compile s f).isSome
  return ⟨s,f⟩

namespace Parser
open TypedArrayBrands (Tokens Reader)

def position : Reader Values.Datum
  | .decimal n :: ts => do
    guard (n ≤ 65536)
    return (.number (.ofNat n),ts)
  | .sign true :: .decimal 1 :: ts => some (.number (.ofInt (-1)),ts)
  | _ => none

def row : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text s :: .dot ::
      .word "search" :: .lp :: .word rx :: .rp :: .comma :: ts => do
    let (expected,.rp :: .semi :: tail) ← position ts | none
    return (⟨s,← literal rx,.locate,expected⟩,tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text s :: .dot ::
      .word m :: .lp :: .word rx :: .comma :: .text template :: .rp ::
      .comma :: .text expected :: .rp :: .semi :: tail => do
    let all ← RegExpTemplate.Parser.method m
    return (⟨s,← literal rx,.replace all template,.text expected⟩,tail)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (a,rest) ← row ts
    return a :: (← rows n rest)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.rows ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpAlternative

