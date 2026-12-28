import Test262RegExpAttributesRun

/-! Accept only fresh partial descriptors with a single getter or a
primitive data value. Accessor functions have no formal parameters.
The separate valueOf form is used by the lastIndex assignment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpAttributes.Parser
open TypedArrayBrands (Tokens Reader)
open Objects (Key)
open PrimitiveHome (key)
open RegExpClosures.Parser (safe body)
open BoxedMethod.Parser (literal)

def attributes : Reader Attribute
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs
  | .word "get" :: .lp :: .rp :: .lc :: xs => do
    let (b,tail) ← body {receiver := true} 16 xs
    return (.getter b,tail)
  | .word "get" :: .colon :: .word ref :: xs => do
    guard (safe ref)
    return (.named ref,xs)
  | .word "value" :: .colon :: xs => do
    let (d,tail) ← literal xs
    return (.data d,tail)
  | _ => none

def modify : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word obj ::
      .comma :: .text k :: .comma :: .lc :: xs => do
    guard (safe obj && ["exec","flags","global","unicode"].any (fun s => key s = .string k))
    let (attr,.rc :: .rp :: .semi :: tail) ← attributes xs | none
    return (.define obj (.string k) attr,tail)
  | .word "var" :: .word name :: .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (safe name)
    let (b,.semi :: tail) ← body {receiver := true} 16 xs | none
    return (.standard (.binding name (.function b)),tail)
  | .word obj :: .dot :: .word "lastIndex" :: .gt :: .lc :: .word "valueOf" ::
      .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (safe obj)
    let (b,.rc :: .semi :: tail) ← body {receiver := true} 16 xs | none
    return (.cursor obj b,tail)
  | .word ref :: .gt :: .word "Symbol" :: .dot :: .word "match" :: .semi :: xs => do
    guard (safe ref)
    return (.symbol ref,xs)
  | _ => none

def compare : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word ref :: xs => do
    guard (safe ref)
    let .comma :: .text t :: tail ← RegExpProtocol.Parser.computed label xs | none
    return (.typeOf ref t,← BigIntMethod.Parser.close none tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (r,.comma :: .word ref :: tail) ← RegExpClosures.Parser.request label xs | none
    guard (safe ref)
    return (.same r ref,← BigIntMethod.Parser.close none tail)
  | _ => none

end JsProof.Test262.RegExpAttributes.Parser
