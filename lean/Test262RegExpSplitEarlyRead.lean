import Test262RegExpSplitEarlyTerms

/-! A single local binding may be reassigned between assertions.
Reject trailing statements and any shadowed intrinsic. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitEarly
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open RegExpWord.Parser (fresh)

def rest (ref : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,.word name :: .gt :: ts => do
    guard (name = ref)
    let (r,xs) ← row ref ts
    return r :: (← rest ref n xs)
  | _,_ => none

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: ts => do
    guard (fresh ("assert" :: RegExpParts.Parser.fixed) name)
    let (r,xs) ← row name ts
    return r :: (← rest name xs.length xs)
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpSplitEarly
