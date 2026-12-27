import Test262StringCastStatement

/-! Permit ASI at a line break between a completed object initializer
and the next var statement. Every remaining token must be consumed. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCast
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)

def tokens : Lex.Tokens → Tokens
  | [] => []
  | ⟨.rc,_,_⟩ :: ⟨.word "var",_,true⟩ :: xs => .rc :: .semi :: .word "var" :: tokens xs
  | token :: xs => token.kind :: tokens xs

def read (env : Scope) : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,xs => do
    let ((next,a),rest) ← step env xs
    return a :: (← read next n rest)
  | 0,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.read {} ts.length (← Parser.header (Parser.tokens ts))
  guard (p.any invokedCall)
  return p

end JsProof.Test262.StringCast
