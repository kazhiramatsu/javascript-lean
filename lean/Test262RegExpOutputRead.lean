import Test262RegExpOutputTerms

/-! The three identifiers in a conversion Script must be fresh
and distinct. Either form consumes every trailing assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpOutput
open TypedArrayBrands (Reader Tokens)

def convert : Tokens → Option Program
  | .word "var" :: .word src :: .gt :: .text s :: .semi :: .word "var" :: .word rx ::
      .gt :: ts => do
    let (q,.semi :: .word "var" :: .word out :: .gt :: .word b :: .semi :: tail) ←
      construct ts | none
    let names : RegExpSweep.Names := ⟨src,rx,out⟩
    guard ([src,rx,out].all Realm.scriptIdentifier && fresh names)
    guard (b = "false" ∨ b = "true")
    let .word lhs :: .gt :: .word r :: .dot :: .word "exec" :: .lp :: .word arg :: .rp ::
        .dot :: .word "toString" :: .lp :: .rp :: tail := tail | none
    guard (lhs = out ∧ r = rx ∧ arg = src)
    let (c,.word "assert" :: .lp :: .word name :: rest) ← equation tail | none
    guard (name = out)
    let [] ← close rest | none
    return .conversion ⟨names,s,q,decide (b = "true"),c⟩
  | _ => none

def project (ts : Tokens) : Option Program := do
  let (p,.word "var" :: .word x :: .gt :: ts) ← prior ts | none
  guard (Realm.scriptIdentifier x)
  let (q,ts) ← construct ts
  let (s,rest) ← argument ts
  guard (!rest.isEmpty)
  return .projection ⟨p,x,q,s,← tests x rest.length rest⟩

abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) : Option Program :=
  let kinds := ts.map Lex.Token.kind
  convert kinds <|> project kinds

end JsProof.Test262.RegExpOutput
