import Test262IteratorInputsTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorInputs
open BoundInvocation (Input Reader scalar)
open PrototypeGuards (lines)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def statement (n : Names) : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma :: ts => do
    let (q,rest) ← match ts with
      | .lp :: .rp :: .arrow :: tail => request n false tail
      | _ => request n true ts
    return (⟨q,.typeError⟩,← finish rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (q,.comma :: tail) ← request n false ts | none
    let (d,rest) ← scalar tail
    return (⟨q,.equal d⟩,← finish rest)
  | ts => do
    let (q,.semi :: rest) ← request n false ts | none
    guard (q.method.suspends)
    return (⟨q,.suspended⟩,rest)

def commands (n : Names) : Nat → Input → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (cmd,tail) ← statement n ts
    return cmd :: (← commands n fuel tail)

def decode (ts : Input) : Option Program := do
  let ((n,initial),tail) ← setup ts
  let cmd :: rest ← commands n 24 tail | none
  return ⟨initial,cmd :: rest⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorInputs
