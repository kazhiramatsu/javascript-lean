import Test262RegExpUnicodeLoopBody

/-! Every helper is defined at Script scope before the first use.
All selected programs contain an actual loop. Standalone syntax
checks use exactly the same implementation as the preceding stage. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeLoop
abbrev lexAll := RegExpGuardScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)

def rows (fs : Functions) (seen : Bool) : Nat → Tokens → Option Program
  | _,[] => if seen then some [] else none
  | fuel+1,ts => do
    if let .word "for" :: _ := ts then
      let (b,rest) ← loop fs ts
      return .loop b :: (← rows fs true fuel rest)
    else
      let (x,rest) ← RegExpUnicodeError.Parser.row ts
      return .direct x :: (← rows fs seen fuel rest)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (fs,rest) ← Parser.functions [] ts.length (ts.map Lex.Token.kind)
  Parser.rows fs false rest.length rest

end JsProof.Test262.RegExpUnicodeLoop
