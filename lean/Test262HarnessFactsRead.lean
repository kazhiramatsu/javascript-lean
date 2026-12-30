import Test262HarnessFactsRun

/-!
Only direct calls on literal operands are accepted. Each branch consumes its own complete input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessFacts
open Values (Number Text Datum)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

namespace Decode
def assertion := take [.word "assert",.dot,.word "sameValue",.lp]

def literal : Tokens → Option (Number × Tokens)
  | ⟨.number n,_⟩::ts => some (.ofNat n,ts)
  | ⟨.tenths n d,_⟩::ts => do pure (← Decimal.ofRatio false (10*n+d) 10,ts)
  | _ => none

def signed (t : Tokens) : Option (Number × Tokens) := do
  let sign := take [.minus] t
  let (value,t) ← literal (sign.getD t)
  pure (if sign.isSome then value.negate else value,t)

def format : Nat → Tokens → Option (List Argument)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let ⟨.word name,_⟩::t ← assertion t | none
    guard (name == "decimalToHexString" || name == "decimalToPercentHexString")
    let (x,t) ← signed (← take [.lp] t)
    let (s,t) ← textToken (← take [.rp,.comma] t)
    let more ← format n (← take [.rp,.semi] t)
    pure (⟨name == "decimalToPercentHexString",x,s⟩::more)

def locales : Nat → Tokens → Option (List (Text × Text))
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← textToken (← take [.word "getLocaleBaseName",.lp] (← assertion t))
    let (value,t) ← textToken (← take [.rp,.comma] t)
    let (_,t) ← textToken (← take [.comma] t)
    let more ← locales n (← take [.rp,.semi] t)
    pure ((x,value)::more)

def nanLoop (ts : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",
    .word "#lt",.word "NaNs",.dot,.word "length",.semi,.word "i"] ts
  let t ← assertion (← take [.increment,.rp,.lc] (← tight t))
  let ⟨.word b,_⟩::t ← take [.word "Number",.dot,.word "isNaN",.lp,.word "NaNs",.lb,
    .word "i",.rb,.rp,.comma] t | none
  guard (b == "true" || b == "false")
  let (_,t) ← textToken (← take [.comma] t)
  let [] ← take [.plus,.word "i",.rp,.semi,.rc] t | none
  pure (.nans (b == "true"))
end Decode

def parse (t : Tokens) : Option Program := do
  if (take [.word "for"] t).isSome then return ← Decode.nanLoop t
  let head ← Decode.assertion t
  if let some tail := take [.word "$MAX_ITERATIONS",.comma] head then
    let (n,rest) ← numberToken tail
    let [] ← take [.rp,.semi] rest | none
    return .limit n
  if (take [.word "getLocaleBaseName"] head).isSome then
    return .locale (← Decode.locales 24 t)
  pure (.hex (← Decode.format 32 t))

end JsProof.Test262.HarnessFacts
