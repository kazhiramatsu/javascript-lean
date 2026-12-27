import Test262RegExpMatchRejectTerms

/-! Repeated mutations and calls use the same helper and heap.
Expected error names only affect the final constructor check. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchReject
abbrev lexAll := RegExpWordScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open StringScripts.Parser (primitive)

def assign : Gate → Tokens → Option Tokens
  | .borrowed,.gt :: xs
  | .constructor,.dot :: .word "constructor" :: .gt :: xs
  | .species,.lb :: .word "Symbol" :: .dot :: .word "species" :: .rb :: .gt :: xs => some xs
  | _,_ => none

def item (n : Names) : Reader Probe
  | .word target :: xs => do
    guard (n.variableName = target)
    let (v,.semi :: .word "assert" :: .dot :: .word "throws" :: .lp :: .word expect ::
      .comma :: .word fn :: tail) ← primitive (← assign n.gate xs) | none
    guard (n.helper = fn ∧ (expect = "TypeError" ∨ expect = "Test262Error"))
    return (⟨v,decide (expect = "TypeError")⟩,← close none tail)
  | _ => none

def items (n : Names) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | k+1,ts => do
    let (x,xs) ← item n ts
    return x :: (← items n k xs)

def read (ts : Tokens) : Option Program := do
  let (n,rest) ← setup ts
  let probes ← items n rest.length rest
  guard (!probes.isEmpty)
  return ⟨n.gate,n.text,probes⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (Parser.kinds false ts)
end JsProof.Test262.RegExpMatchReject
