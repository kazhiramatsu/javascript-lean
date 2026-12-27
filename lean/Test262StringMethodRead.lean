import Test262StringMethodInputs

/-! The constructor in assert.throws can be local or qualified by the
exact realm binding. Its identity is compared with the thrown object's
constructor even when the outer expression is local. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringMethod
abbrev lexAll := DataViewNumericScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)

def constructor (env : Scope) : Reader BigIntMethod.Origin
  | .word "TypeError" :: rest => some (.current,rest)
  | .word base :: .dot :: .word "TypeError" :: rest => do
    guard (env.foreign = some base)
    return (.foreign,rest)
  | _ => none

def assertion (env : Scope) : Reader Assertion
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (action,.comma :: .text expected :: tail) ← use env.alias xs | none
    return (⟨action,.text expected⟩,← close none tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => do
    let (origin,.comma :: .word "function" :: .lp :: .rp :: .lc :: xs) ← constructor env xs | none
    let (action,tail) ← use env.alias xs
    return (⟨action,.typeError origin⟩,← close none (← blockEnd tail))
  | _ => none

def assertions (env : Scope) : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (a,rest) ← assertion env xs
    return a :: (← assertions env n rest)

end Parser

def read (host : Bool) (ts : Lex.Tokens) : Option Program := do
  let (env,tail) ← Parser.setup host (BigIntMethod.kinds false ts)
  return ⟨env.ref,← Parser.assertions env tail.length tail⟩

abbrev parse := read false

end JsProof.Test262.StringMethod
