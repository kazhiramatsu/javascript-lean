import Test262RegExpResultTerms

/-! The replacement site uses the same receiver variable as the exec
assignment. The right-hand side closes over the result binding rather
than creating a fresh result on each invocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpResult.Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd close)
open RegExpProtocol.Parser (assertion computed error)

def assignment (rx name : String) : Tokens → Option Tokens
  | .word obj :: .dot :: .word "exec" :: .gt :: .word "function" :: .lp :: .rp ::
      .lc :: .word "return" :: .word ref :: xs => do
    guard (obj = rx ∧ ref = name)
    let .semi :: tail ← blockEnd xs | none
    return tail
  | _ => none

def header : Reader (String × RegExpSyntax.Literal × Fields)
  | .word "var" :: .word rx :: .gt :: .word pat :: .semi ::
      .word "var" :: .word name :: .gt :: .lc :: xs => do
    guard (fresh ["arguments","eval"] rx ∧ fresh [rx,"arguments","eval"] name)
    let source ← RegExpSyntax.literal pat
    guard (!source.flags.contains 103)
    let (fields,.semi :: tail) ← members field [] 64 xs | none
    return ((rx,source,fields),← assignment rx name tail)
  | _ => none

def call (rx : String) : Reader (Text × Text)
  | .word obj :: xs => do
    guard (obj = rx)
    let .lp :: .text s :: .comma :: .text q :: .rp :: rest ← computed .replace xs | none
    return ((s,q),rest)
  | _ => none

def probe (rx : String) : Reader Probe
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((s,q),tail) ← call rx xs
    return (⟨s,q,.failure (← error name)⟩,← close none (← blockEnd tail))
  | .word "assert" :: .dot :: .word name :: .lp :: xs => do
    let ((s,q),.comma :: tail) ← call rx xs | none
    let (want,rest) ← assertion name tail
    return (⟨s,q,want⟩,rest)
  | _ => none

def more (rx : String) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | n+1,xs => do
    let (s,tail) ← probe rx xs
    return s :: (← more rx n tail)
  | _,_ => none

end JsProof.Test262.RegExpResult.Parser
