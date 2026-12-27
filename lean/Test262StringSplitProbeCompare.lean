import Test262StringSplitProbeSyntax

/-! Each observation consumes its own complete harness call. The fallback
for sampled properties accepts literal indices in the array index range,
static lengths, receiver string lengths and explicit text conversion.
Expected array loops use the shared exhaustive comparison parser. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12500

namespace JsProof.Test262.StringSplitProbe.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open StringSplit.Parser (Scope)

def resultTag (result : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Array" :: .dot ::
      .word "isArray" :: .lp :: .word used :: .rp :: .comma :: .word "true" :: rest => do
    guard (result = used)
    close none rest
  | xs => StringSplit.Parser.constructor result xs

def size (env : Scope) : Reader Bound
  | .decimal n :: xs => do
    guard (n ≤ Objects.Arrays.maxLength)
    return (.constant n,← close none xs)
  | .word used :: .dot :: .word "length" :: xs => do
    let (name,v) ← env.bound
    guard (name = used ∧ admissible v = true)
    return (.subject,← close none xs)
  | _ => none

def element (env : Scope) : Reader Element
  | .text s :: xs => some (.literal (.text s),xs)
  | .word "undefined" :: xs => some (.literal .undef,xs)
  | .word used :: .dot :: .word "toString" :: .lp :: .rp :: xs => do
    let (name,.plain (.simple (.boxed (.datum (.number _))))) ← env.bound | none
    guard (name = used)
    return (.asText,xs)
  | .word used :: xs => do
    let (name,.plain (.simple (.atom (.datum (.text _))))) ← env.bound | none
    guard (name = used)
    return (.subject,xs)
  | _ => none

def selected (env : Scope) (name : String) : Nat → Reader Samples
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word used :: .lb ::
      .decimal n :: .rb :: .comma :: xs := ts | return ([],ts)
    guard (name = used ∧ n < Objects.Arrays.maxLength)
    let (e,rest) ← element env xs
    let (fields,tail) ← selected env name fuel (← close none rest)
    return ((n,e) :: fields,tail)

def tests (env : Scope) (name : String) (ts : Tokens) : Option (Observation × Tokens) := do
  if let some test := StringSplit.Parser.observe env name ts then
    if let .units := test then
      let (_,v) ← env.bound
      guard (admissible v)
    return (.whole test,[])
  guard env.reference.isNone
  let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word used :: .dot ::
    .word "length" :: .comma :: xs ← resultTag name ts | none
  guard (name = used)
  let (b,rest) ← size env xs
  let (fields,tail) ← selected env name rest.length rest
  return (.sample b fields,tail)

end JsProof.Test262.StringSplitProbe.Parser
