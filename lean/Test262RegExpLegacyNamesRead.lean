import Test262RegExpLegacyNamesRun
import Test262RegExpArrayTerms
import Test262RegExpUnicodeScan

/-! Parse the entire script. No declaration, shadowed method or
mutable variable is accepted. Compile each actual unflagged literal
before evaluating any assertion or harness expectation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpLegacyNames
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def literal (s : String) : Option Text := do
  let '/' :: body := bytes s | none
  let '/' :: rev := body.reverse | none
  let raw := rev.reverse.map Char.toNat
  guard ((compile raw []).isSome)
  return raw

def direct (truth : Bool) : Reader Row
  | .word rx :: .dot :: .word "test" :: .lp :: .text input :: .rp :: xs => do
    return (.truth ⟨← literal rx,input⟩ truth,← close none xs)
  | _ => none

def row : Reader Row
  | .word "assert" :: .lp :: .bang :: xs => direct false xs
  | .word "assert" :: .lp :: xs => direct true xs
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .lb :: xs => do
    let (ds,.comma :: .text input :: .dot :: .word "match" :: .lp :: .word rx :: .rp :: tail)
      ← RegExpArray.Parser.items xs.length xs | none
    return (.array ds ⟨← literal rx,input⟩,← close none tail)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | k+1,ts => do
    let (r,tail) ← row ts
    return r :: (← rows k tail)
  | _,_ => none
end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.rows ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpLegacyNames
