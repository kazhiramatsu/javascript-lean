import Test262RegExpPointRun

/-! The source consists of complete test assertions on literal
receivers. The sole argument and optional diagnostic are strings. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPoint
open BigIntMethod.Parser (close)
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := RegExpDelimiterScan.lexAll

def assertion : Reader Case
  | .word "assert" :: .lp :: ts => do
    let (expected,ts) := match ts with
      | .bang :: xs => (false,xs)
      | _ => (true,ts)
    let .word name :: .dot :: .word "test" :: .lp :: .text s :: .rp :: tail := ts | none
    return (⟨← literal name,s,expected⟩,← close none tail)
  | _ => none

def read : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (stmt,tail) ← assertion ts
    return stmt :: (← read n tail)
  | _,_ => none

def parse (ts : Lex.Tokens) :=
  if ts.isEmpty then none else read ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpPoint
