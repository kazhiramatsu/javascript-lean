import Test262RegExpMatchErrorRun
import Test262RegExpMatchScan
import Test262RegExpMatchRejectTerms

/-! Parse only closed throwing methods and descriptor literals.
Message arguments must be side-effect-free strings. The opaque
valueOf trap is useful only when it remains unreachable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchError.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open PrimitiveHome (key)

def raiseBody : Tokens → Option Tokens
  | .lp :: .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .rp :: xs
  | .lp :: .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .rp :: xs => blockEnd xs
  | _ => none

def member (expected : String) : Tokens → Option Tokens
  | .word name :: xs => do
    guard (expected = name)
    raiseBody xs
  | _ => none

def blocked : Tokens → Option Tokens
  | .word "valueOf" :: .lp :: .rp :: .lc :: .word "ERROR" :: .lp :: .text _ :: .rp :: xs =>
    blockEnd xs
  | _ => none

def descriptor : Reader Change
  | .text k :: .comma :: .lc :: .word "get" :: xs => do
    let .rc :: .rp :: .semi :: tail ← raiseBody xs | none
    if Objects.Key.string k = Objects.SpeciesConstructor.ctorKey then
      return (.getConstructor,tail)
    guard (Objects.Key.string k = Objects.Strings.Protocol.flags)
    return (.getFlags,tail)
  | .text k :: .comma :: .lc :: .word "value" :: .colon :: .lc :: xs => do
    guard (Objects.Key.string k = Objects.Strings.Protocol.flags)
    let .comma :: tail ← blocked xs | none
    let .rc :: .rc :: .rp :: .semi :: rest ← member "toString" tail | none
    return (.flags,rest)
  | _ => none

def species : Reader Change
  | .word "get" :: .lb :: .word "Symbol" :: .dot :: .word "species" :: .rb :: xs => do
    let .rc :: .semi :: rest ← raiseBody xs | none
    return (.getSpecies,rest)
  | .lb :: .word "Symbol" :: .dot :: .word "species" :: .rb :: .colon ::
      .word "function" :: xs => do
    let .rc :: .semi :: rest ← raiseBody xs | none
    return (.callSpecies,rest)
  | _ => none

def change (name : String) : Reader Change
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word obj :: .comma :: xs => do
    guard (name = obj)
    descriptor xs
  | .word obj :: .dot :: .word "constructor" :: .gt :: .lc :: xs => do
    guard (name = obj)
    species xs
  | .word obj :: .dot :: .word "lastIndex" :: .gt :: .lc :: xs => do
    guard (name = obj)
    let .rc :: .semi :: rest ← member "valueOf" xs | none
    return (.number,rest)
  | _ => none

def expect : Reader Bool
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: tail => do
    guard (error = "Test262Error" ∨ error = "TypeError")
    return (decide (error = "Test262Error"),tail)
  | _ => none

def endCase (ts : Tokens) : Option Unit := do
  let [] ← close none ts | none
  return ()

end JsProof.Test262.RegExpMatchError.Parser
