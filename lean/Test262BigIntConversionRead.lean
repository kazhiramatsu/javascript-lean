import Test262BigIntConversionArgument

/-! Source assertions and local names. A counter or boolean marker
must have its checked initializer before being used in a closure.
A bound object is immutable in this grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.BigIntConversion.Parser

def call (env : Scope) : Reader Arg
  | .word "BigInt" :: .lp :: xs => do
    let (x,.rp :: xs) ← arg env xs | none
    return (x,xs)
  | _ => none

def failure : Reader BigIntConversion.Result
  | .word "TypeError" :: xs => some (.typeError,xs)
  | .word "RangeError" :: xs => some (.rangeError,xs)
  | .word "SyntaxError" :: xs => some (.syntaxError,xs)
  | .word "Test262Error" :: xs => some (.testError,xs)
  | _ => none

def close : Tokens → Option Tokens
  | .rp :: .semi :: rest | .comma :: .text _ :: .rp :: .semi :: rest => some rest
  | _ => none

def observation (env : Scope) : Reader Op
  | .word "throws" :: .lp :: xs => do
    let (error,.comma :: .word "function" :: .lp :: .rp :: .lc :: xs) ← failure xs | none
    let (x,.semi :: .rc :: tail) ← call env xs | none
    return (.expect x error,← close tail)
  | .word "sameValue" :: .lp :: .word name :: .comma :: .decimal n :: xs => do
    guard (env.count = some name ∧ n ≤ 2^53)
    return (.count n,← close xs)
  | .word "sameValue" :: .lp :: .word name :: .comma :: .word b :: xs => do
    guard (env.first = some name ∧ (b = "true" ∨ b = "false"))
    return (.flag (b == "true"),← close xs)
  | .word "sameValue" :: .lp :: xs => do
    let (x,.comma :: xs) ← call env xs | none
    let (v,tail) ← big xs
    return (.expect x (.value v),← close tail)
  | _ => none

def declaration (env : Scope) (name : String) : Reader (Scope × Option Op)
  | .word "true" :: .semi :: xs => do
    guard (env.first.isNone)
    return (({env with first := some name},none),xs)
  | .decimal 0 :: .semi :: xs => do
    guard (env.count.isNone)
    return (({env with count := some name},none),xs)
  | .text units :: .semi :: xs => do
    guard (env.text.isNone)
    return (({env with text := some name},some (.assign units)),xs)
  | .lc :: xs => do
    guard (env.obj.isNone)
    let (m,.semi :: rest) ← fields env 3 {} xs | none
    return (({env with obj := some (name,m)},none),rest)
  | _ => none

def loop (env : Scope) : Reader Op
  | .lp :: .word "let" :: .word i :: .gt :: .decimal 0 :: .semi :: .word j ::
    .logical .coalesce :: .decimal count :: .semi :: .word k :: .question :: .rp ::
    .word name :: .word "+=" :: .text piece :: .semi :: xs => do
      guard (env.safe i && i == j && i == k && env.text == some name)
      guard (count ≤ 1024 ∧ piece.length ≤ 1024)
      return (.build count piece,xs)
  | _ => none

def statement (env : Scope) : Reader (Scope × Option Op)
  | .word "assert" :: .dot :: xs => do
    let (op,tail) ← observation env xs
    return ((env,some op),tail)
  | .word "for" :: xs => do
    let (op,tail) ← loop env xs
    return ((env,some op),tail)
  | .word kind :: .word name :: .gt :: xs => do
    guard ((kind == "var" || kind == "let") && env.safe name)
    declaration env name xs
  | .word name :: .gt :: .text t :: .semi :: tail => do
    guard (env.text = some name)
    return ((env,some (.assign t)),tail)
  | _ => none

end JsProof.Test262.BigIntConversion.Parser
