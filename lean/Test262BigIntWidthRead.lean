import Test262BigIntWidthObject

/-! The actual function name selects the signed or unsigned rule.
Either missing argument is evaluated as undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.BigIntWidth.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntConversion.Parser (close big)

def inputs (env : Scope) : Reader (Input × Input)
  | .rp :: rest => some ((.direct .undef,.direct .undef),rest)
  | xs => do
    let (bits,tail) ← argument env xs
    match tail with
    | .rp :: rest => return ((bits,.direct .undef),rest)
    | .comma :: xs =>
      let (bigint,.rp :: rest) ← argument env xs | none
      return ((bits,bigint),rest)
    | _ => none

def invocation (env : Scope) : Reader Call
  | .word "BigInt" :: .dot :: .word key :: .lp :: xs => do
    let k ← lookup key
    let ((bits,bigint),rest) ← inputs env xs
    return (⟨k,bits,bigint⟩,rest)
  | _ => none

def fault (env : Scope) : String → Option Fault
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | "SyntaxError" => some .syntaxError
  | "Test262Error" => some .harness
  | name => if env.custom == some name then some .custom else none

def typeof : Reader (Option Kind)
  | .word "BigInt" :: .dot :: .word key :: xs => do return (some (← lookup key),xs)
  | .word "BigInt" :: xs => some (none,xs)
  | _ => none

def same (env : Scope) : Reader Statement
  | .word "typeof" :: xs => do
    let (target,.comma :: .text expected :: xs) ← typeof xs | none
    return (.typeOf target expected,← close xs)
  | .word name :: .comma :: .decimal n :: xs => do
    guard (env.counter = some name ∧ n ≤ 2^53)
    return (.count n,← close xs)
  | xs => do
    let (p,.comma :: xs) ← invocation env xs | none
    let (n,tail) ← big xs
    return (.invoke p (.exactValue (.value n)),← close tail)

def statement (env : Scope) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => same env xs
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let e ← fault env name
    let (p,.semi :: .rc :: rest) ← invocation env xs | none
    return (.invoke p (.exactValue (.error e)),← close rest)
  | xs => do
    let (p,.semi :: rest) ← invocation env xs | none
    return (.invoke p .returns,rest)

end JsProof.Test262.BigIntWidth.Parser
