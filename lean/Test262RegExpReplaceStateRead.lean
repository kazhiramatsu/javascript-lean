import Test262RegExpReplaceStateTerms

/-! A checked replacement call or an uninspected normal completion
followed by an ordinary property assertion. The same named object
can be used again after an exception is caught. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpReplaceState
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open RegExpProtocol.Parser (assertion error)

def observation : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((r,d),tail) ← call xs
    return (.use r d (.result (.failure (← error name))),← close none (← blockEnd tail))
  | .word "assert" :: .dot :: .word name :: .lp :: xs => do
    let ((r,d),.comma :: tail) ← call xs | none
    let (want,rest) ← assertion name tail
    return (.use r d (.result want),rest)
  | ts => do
    let ((r,d),.semi :: tail) ← call ts | none
    return (.use r d (.result .ignore),tail)

def read : Nat → Tokens → Option Program
  | _,[] => some []
  | fuel+1,ts => do
    let (s,tail) ← observation ts <|> base ts
    return s :: (← read fuel tail)
  | _,_ => none

def used : Statement → Bool
  | .use .. => true
  | _ => false

def checked : Statement → Bool
  | .use _ _ (.result .ignore) => false
  | .use _ _ (.result _) | .base (.standard (.equal ..)) => true
  | _ => false

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let p ← Parser.read ts.length (ts.map Lex.Token.kind)
  guard (p.any Parser.used && p.any Parser.checked)
  return p

end JsProof.Test262.RegExpReplaceState
