import Test262ReflectAbruptTerms

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectAbrupt
open DescriptorScripts.Parser (Tokens Reader)

def expected : String → Option Expected
  | "TypeError" => some .typeError
  | "Test262Error" => some .testError
  | _ => none

def command : Reader Statement
  | .word "var" :: .word x :: .gt :: ts => do
    guard (localName x)
    let (spec,rest) ← initializer ts
    return (.declare x spec,rest)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma ::
    .text key :: .comma :: .lc :: .word kind :: .colon :: ts => do
    guard (localName x && (kind == "get" || kind == "set"))
    let .rc :: .rp :: .semi :: rest ← throwing ts | none
    return (.accessor x key (kind == "set"),rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: .word "Reflect" :: .dot :: .word name ::
    .lp :: ts => do
    let (vs,.semi :: .rc :: .rp :: .semi :: rest) ← operands ts.length ts | none
    return (.check (← expected error) (← method name) vs,rest)
  | _ => none

def reader : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (first,rest) ← command ts
    return first :: (← reader n rest)

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (intact ts)
  reader ts.length (ts.map Lex.Token.kind)

theorem parsed {ts : Lex.Tokens} {p : List Statement} (ok : parse ts = some p) :
    intact ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ReflectAbrupt
