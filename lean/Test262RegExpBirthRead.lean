import Test262RegExpBirthTerms

/-! One named literal with ordered property assertions, one direct
instance check or two separately declared initializers. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBirth
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def compare (a b : Binding) : Tokens → Option Program
  | .word "assert" :: .dot :: .word method :: .lp :: .word left ::
      .comma :: .word right :: xs => do
    guard (a.name ≠ b.name ∧ a.name = left ∧ b.name = right)
    let [] ← close none xs | none
    match method with
    | "sameValue" => some (.compare a b true)
    | "notSameValue" => some (.compare a b false)
    | _ => none
  | _ => none

def named (ts : Tokens) : Option Program := do
  let (a,xs) ← declaration ts
  if let .word "var" :: _ := xs then
    let (b,rest) ← declaration xs
    return ← compare a b rest
  return .flags a (← flags a.name xs.length xs)

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  let kinds := ts.map Lex.Token.kind
  Parser.immediate kinds <|> Parser.named kinds

end JsProof.Test262.RegExpBirth
