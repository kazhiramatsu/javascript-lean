import Test262RegExpGlobalTerms

/-! Admit either order of count reset and public flag write by reading
both as ordinary statements. Each probe ends with an assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobal
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens Reader)

def probe (n : Names) : Reader Statement
  | .word rx :: xs => do
    guard (rx = n.rx)
    let .lp :: .text s :: .rp :: .semi :: tail ← RegExpProtocol.Parser.computed .matches xs | none
    let (d,rest) ← expected n.body.counter tail
    return (.probe s d,rest)
  | _ => none

def more (n : Names) : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | fuel+1,ts => do
    let (s,xs) ← create n ts <|> edit n ts <|> probe n ts
    return s :: (← more n fuel xs)
  | _,_ => none

def checked : Statement → Bool
  | .probe .. => true
  | _ => false

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (n,xs) ← Parser.header (ts.map Lex.Token.kind)
  let program ← Parser.more n xs.length xs
  guard (program.any Parser.checked)
  return ⟨n.body,program⟩

end JsProof.Test262.RegExpGlobal
