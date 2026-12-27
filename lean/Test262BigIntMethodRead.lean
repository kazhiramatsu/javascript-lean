import Test262BigIntMethodInputs

/-! The minus sign of an unparenthesized expression would bind
outside a member call, so negative literal receivers require grouping. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.BigIntMethod.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntWidth (Input)
open BigIntConversion.Parser (big)

def defaultArg := Input.direct .undef

def args (m : Method) : Reader Input
  | .rp :: rest => some (defaultArg,rest)
  | xs => do
    guard (m = .toString)
    let (arg,.rp :: rest) ← BigIntWidth.Parser.argument {} xs | none
    return (arg,rest)

def indirect (env : Scope) (m : Method) : Reader (Receiver × Method × Input)
  | .lp :: xs => do
    let (x,tail) ← subject env xs
    match tail with
    | .rp :: rest => return ((x,m,defaultArg),rest)
    | .comma :: xs =>
      let (v,tail) ← args m xs
      return ((x,m,v),tail)
    | _ => none
  | _ => none

def direct (x : Receiver) : Reader (Receiver × Method × Input)
  | .dot :: .word key :: .lp :: xs => do
    let m ← method key
    let (arg,rest) ← args m xs
    return ((x,m,arg),rest)
  | _ => none

def expression (env : Scope) : Reader (Receiver × Method × Input)
  | .word name :: .dot :: .word "call" :: xs => do
    let k ← captured env name
    indirect env k xs
  | .word "BigInt" :: .dot :: .word "prototype" :: .dot :: .word key :: xs => do
    let k ← method key
    match xs with
    | .dot :: .word "call" :: tail => indirect env k tail
    | .lp :: tail =>
      let (arg,rest) ← args k tail
      return ((.prototype,k,arg),rest)
    | _ => none
  | .lp :: xs => do
    let (z,.rp :: tail) ← big xs | none
    direct (receiver z) tail
  | .bigint z :: xs => direct (receiver z) xs
  | .word "BigInt" :: .lp :: xs => do
    let (v,.rp :: tail) ← BigIntWidth.Parser.primitiveValue xs | none
    direct (.computed none v) tail
  | _ => none

def result : Reader Result
  | .text s :: tail => some (.value (.text s),tail)
  | xs => do
    let (z,tail) ← big xs
    return (.value (.big z),tail)

-- The closing brace of an assertion body permits a missing semicolon.
def blockEnd : Tokens → Option Tokens
  | .semi :: .rc :: tail | .rc :: tail => some tail
  | _ => none

def close (loopVar : Option String) (ts : Tokens) : Option Tokens := do
  let rest ← match ts with
    | .comma :: .text _ :: .sign false :: .word name :: rest =>
      if loopVar == some name then some rest else none
    | .comma :: .text _ :: rest => some rest
    | rest => some rest
  match rest with
  | .rp :: .semi :: xs => return xs
  | [.rp] => return []
  | _ => none

def fixed (env : Scope) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word name :: .comma :: .text expected :: xs => do
    let target ← if name = "BigInt" then some none else (captured env name).map some
    return (.typeOf target expected,← close none xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((x,k,arg),.comma :: tail) ← expression env xs | none
    let (expected,rest) ← result tail
    return (.fixed x k arg expected,← close none rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let err ← BigIntWidth.Parser.fault {} name
    let ((x,k,arg),rest) ← expression env xs
    let tail ← blockEnd rest
    return (.fixed x k arg (.error err),← close none tail)
  | _ => none

end JsProof.Test262.BigIntMethod.Parser
