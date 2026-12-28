import Test262RegExpInvocationTerms

/-! Read and evaluate all four assertions on the same captured frame. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpInvocation
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open BoxedMethod.Parser (literal)

def actual (name : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word left :: xs => do
    guard (name = left)
    return xs
  | _ => none

def assertions (x : Input) (m : Method) (ts : Tokens) : Option Program := do
  let .comma :: xs ← actual x.names.count ts | none
  let (count,tail) ← literal xs
  let .comma :: .word receiver :: more ← actual x.names.self (← close none tail) | none
  guard (receiver = x.receiver)
  let .dot :: .word "length" :: .comma :: xs ← actual x.names.args (← close none more) | none
  let (length,tail) ← literal xs
  let .lb :: .decimal 0 :: .rb :: .comma :: xs ← actual x.names.args (← close none tail) | none
  let (item,last) ← literal xs
  let [] ← close none last | none
  return ⟨x.source,x.fields,x.names,m,count,length,item⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (x,xs) ← Parser.before (ts.map Lex.Token.kind)
  let (m,tail) ← Parser.call x (← Parser.body x xs)
  Parser.assertions x m tail

end JsProof.Test262.RegExpInvocation
