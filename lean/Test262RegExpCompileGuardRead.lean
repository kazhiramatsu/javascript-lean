import Test262RegExpCompileGuardTerms

/-! Complete source selection. Cursor reads and writes require a
declared regexp receiver. Extracted method calls use Function.call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpCompileGuard
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def subject : Site → String → Bool
  | .bound k _,name => decide (k = name)
  | _,_ => false

def command (site : Site) : Reader Command
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => thrown site xs
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" :: xs => do
    let .comma :: .text s :: tail ← typeExpr site xs | none
    return (.typeof s,← close none tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word k :: .dot ::
    .word "lastIndex" :: .comma :: .decimal n :: xs => do
    guard (subject site k && decide (n ≤ 2^53))
    return (.index n,← close none xs)
  | .word k :: .dot :: .word "lastIndex" :: .gt :: .decimal n :: .semi :: xs => do
    guard (subject site k && decide (n ≤ 2^53))
    return (.given n,xs)
  | _ => none

def body (site : Site) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | n+1,ts => do
    let (c,xs) ← command site ts
    return c :: (← body site n xs)
  | 0,_ => none

def invokes : Command → Bool
  | .throws .. => true
  | _ => false

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (site,xs) ← Parser.setup (ts.map Lex.Token.kind)
  let cs ← Parser.body site xs.length xs
  guard (cs.any Parser.invokes)
  return ⟨site,cs⟩

end JsProof.Test262.RegExpCompileGuard
