import Test262RegExpSplitEarlyRun

/-! Object literals, a throwing species accessor and exactly one
borrowed call in each assertion callback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSplitEarly.Parser
open TypedArrayBrands (Tokens Reader)
open RegExpMatchError.Parser (expect raiseBody)
open RegExpProtocol.Parser (computed kind)
open BigIntMethod.Parser (blockEnd close)

def define (ref : String) : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word fn :: .comma ::
      .word "Symbol" :: .dot :: .word "species" :: .comma :: .lc :: .word "get" ::
      .colon :: .word "function" :: xs => do
    guard (fn = ref)
    let .rc :: .rp :: .semi :: rest ← raiseBody xs | none
    return rest
  | _ => none

def source (ref : String) : Reader Source
  | .lc :: .word "get" :: .word key :: xs => do
    let .rc :: .semi :: tail ← raiseBody xs | none
    if key = "constructor" then return (.constructorGetter,tail)
    guard (key = "flags")
    return (.flagsGetter,tail)
  | .lc :: .word "flags" :: .colon :: .lc :: .word "toString" :: .colon ::
      .word "function" :: xs => do
    let .rc :: .rc :: .semi :: tail ← raiseBody xs | none
    return (.conversion,tail)
  | .lc :: .word "flags" :: .colon :: .word "Symbol" :: .dot :: .word k ::
      .rc :: .semi :: tail => do
    return (.symbol (← kind k),tail)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: .semi :: xs => do
    return (.speciesGetter,← define ref xs)
  | _ => none

def receiver (ref : String) : Source → Tokens → Option Tokens
  | .speciesGetter,.lc :: .word "constructor" :: .colon :: .word name :: .rc :: .rp :: tail =>
    if name = ref then some tail else none
  | .speciesGetter,_ => none
  | _,.word name :: .rp :: tail => if name = ref then some tail else none
  | _,_ => none

def row (ref : String) (ts : Tokens) : Option (Row × Tokens) := do
  let (src,xs) ← source ref ts
  let (harness,.word "RegExp" :: .dot :: .word "prototype" :: ys) ← expect xs | none
  let .dot :: .word "call" :: .lp :: zs ← computed .split ys | none
  let tail ← receiver ref src zs
  return (⟨src,harness⟩,← close none (← blockEnd tail))

end JsProof.Test262.RegExpSplitEarly.Parser
