import Test262RegExpGlobalRun

/-! The count and receiver are captured bindings declared in this
script. Global spellings, well-known symbols and the callback name
are disjoint from all other binders. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17000
namespace JsProof.Test262.RegExpGlobal.Parser
open TypedArrayBrands (Tokens Reader)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (close blockEnd)
open BoxedMethod.Parser (literal)

structure Names where
  fn : String
  rx : String
  body : RegExpGlobal.Function

def callback : Reader RegExpGlobal.Function
  | .word count :: .word "+=" :: .decimal 1 :: .semi ::
      .word "if" :: .lp :: .word name :: .equal true false :: .decimal 1 :: .rp ::
      .lc :: .word "return" :: .lb :: .text s :: .rb :: xs => do
    guard (count = name)
    let .word "return" :: .word "null" :: tail ← blockEnd xs | none
    return (⟨count,s⟩,← blockEnd tail)
  | _ => none

def header : Reader Names
  | .word "var" :: .word name :: .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (body,.semi :: .word "var" :: .word rx :: .comma :: .word unused ::
        .comma :: .word counter :: .semi :: tail) ← callback xs | none
    guard (body.counter = counter)
    let fixed := ["arguments","eval"]
    guard (fresh fixed name && fresh (name :: fixed) rx &&
      fresh (rx :: name :: fixed) unused && fresh (unused :: rx :: name :: fixed) counter)
    return (⟨name,rx,body⟩,tail)
  | _ => none

def create (n : Names) : Reader Statement
  | .word left :: .gt :: .word pat :: .semi :: .word base :: .dot :: .word "exec" :: .gt ::
      .word fn :: .semi :: .word "Object" :: .dot :: .word "defineProperty" :: .lp ::
      .word ref :: .comma :: .text k :: .comma :: .lc :: .word "writable" ::
      .colon :: .word "true" :: .rc :: .rp :: .semi :: xs => do
    guard (left = n.rx ∧ base = n.rx ∧ ref = n.rx ∧ fn = n.fn)
    guard (Objects.Key.string k = Objects.RegExpFlags.Flag.global.key)
    return (.fresh (← RegExpSyntax.literal pat),xs)
  | _ => none

def operand : Reader Operand
  | .lc :: .rc :: xs => some (.object,xs)
  | .word "Symbol" :: .dot :: .word name :: xs => do
    return (.symbol (← RegExpProtocol.Parser.kind name),xs)
  | ts => do
    let (v,tail) ← literal ts
    return (.constant v,tail)

def edit (n : Names) : Reader Statement
  | .word name :: .gt :: .decimal 0 :: .semi :: xs => do
    guard (name = n.body.counter)
    return (.clear,xs)
  | .word rx :: .dot :: .word "global" :: .gt :: xs => do
    guard (rx = n.rx)
    let (v,.semi :: tail) ← operand xs | none
    return (.flag v,tail)
  | _ => none

def expected (counter : String) : Reader Values.Datum
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .comma :: xs => do
    guard (counter = name)
    let (d,tail) ← literal xs
    return (d,← close none tail)
  | _ => none

end JsProof.Test262.RegExpGlobal.Parser
