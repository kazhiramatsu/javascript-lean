import Test262RegExpTextSeparatorRun
import Test262RegExpModifierSlices

/-! The slash token must end at the second slash. The parser
admits neither flags nor a slash within the pattern. A dense
expected array may contain text or undefined capture values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.RegExpTextSeparator
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Datum Text)

def pattern (raw : String) : Option Text := do
  let '/' :: chars := bytes raw | none
  let '/' :: rev := chars.reverse | none
  guard (!rev.isEmpty && rev.length ≤ 160 && rev.all fun c =>
    32 ≤ c.toNat && c.toNat < 127 && c != '/')
  return rev.reverse.map Char.toNat

def element : Reader Datum
  | .text s :: ts => some (.text s,ts)
  | .word "undefined" :: ts => some (.undef,ts)
  | _ => none

def elements : Nat → Reader (List Datum)
  | _,.rb :: ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (d,tail) ← element ts
    match tail with
    | .comma :: xs => do
      let (ds,rest) ← elements n xs
      return (d :: ds,rest)
    | .rb :: rest => some ([d],rest)
    | _ => none

def row : Reader Row
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .text s ::
      .dot :: .word "split" :: .lp :: .word raw :: .rp :: .comma :: .lb :: ts => do
    let sep ← pattern raw
    let (expect,tail) ← elements 64 ts
    return (⟨s,sep,expect⟩,← BigIntMethod.Parser.close none tail)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (r,xs) ← row ts
    return r :: (← rows n xs)

end Parser

def parse (tokens : Lex.Tokens) : Option Program := do
  let r :: tail ← Parser.rows 64 (tokens.map Lex.Token.kind) | none
  return r :: tail

end JsProof.Test262.RegExpTextSeparator
