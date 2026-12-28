import Test262RegExpCompilePropertiesFields

/-! Match complete Object.defineProperties calls, branded compile
calls, and literal numeric expectations on the declared observers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17000
namespace JsProof.Test262.RegExpCompileProperties.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def known (s : Setup) (k : String) := decide (k = s.left ∨ k = s.right)

def command (s : Setup) : Reader Command
  | .word "Object" :: .dot :: .word "defineProperties" :: .lp :: .word k ::
      .comma :: .word name :: .rp :: .semi :: xs => do
    guard (known s k && decide (name = s.name))
    return (.define k,xs)
  | .word k :: .dot :: .word "compile" :: .lp :: .word target :: .rp :: .semi :: xs => do
    guard (known s k && known s target)
    return (.copy k target,xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name ::
      .comma :: .decimal n :: xs => do
    guard (s.counters.contains name && decide (n ≤ 2^53))
    return (.check name n,← close none xs)
  | _ => none

def body (s : Setup) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | n+1,ts => do
    let (c,more) ← command s ts
    return c :: (← body s n more)
  | 0,_ => none

def defines : Command → Bool
  | .define _ => true
  | _ => false

def copies : Command → Bool
  | .copy .. => true
  | _ => false

def observes : Command → Bool
  | .check .. => true
  | _ => false

end JsProof.Test262.RegExpCompileProperties.Parser
