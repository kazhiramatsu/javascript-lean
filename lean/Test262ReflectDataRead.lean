import Test262ReflectDataTerms

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectData
open DescriptorScripts.Parser (Tokens Reader)

def command : Reader Command
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ts
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: ts => compareNames ts
  | .word "Object" :: .dot :: .word "freeze" :: .lp :: .word x :: .rp :: .semi :: ts => do
    guard (nameOK x)
    return (.freeze x,ts)
  | .word "var" :: .word x :: .gt :: .word "Reflect" :: ts => do
    guard (nameOK x)
    apply (.declare x) (.word "Reflect" :: ts)
  | .word x :: .gt :: .word "Reflect" :: ts => do
    guard (nameOK x)
    apply (.assign x) (.word "Reflect" :: ts)
  | .word "Reflect" :: ts => apply .discard (.word "Reflect" :: ts)
  | ts => do
    let (s,rest) ← DescriptorScripts.Parser.statement ts
    guard (setupOK s)
    return (.setup s,rest)

def reader : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (first,rest) ← command ts
    return first :: (← reader n rest)

def parse (ts : Lex.Tokens) : Option (List Command) := do
  guard (DescriptorScripts.contiguous ts)
  reader ts.length (ts.map Lex.Token.kind)

theorem parsed {ts : Lex.Tokens} {p : List Command} (ok : parse ts = some p) :
    DescriptorScripts.contiguous ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ReflectData
