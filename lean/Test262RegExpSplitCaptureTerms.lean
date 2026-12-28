import Test262RegExpSplitCaptureRun
import Test262RegExpSplitBorrowRead

/-! Two constructor bodies. One records its flags argument. The other
records this and the arguments object. Reading a captured local cannot
be confused with reading a formal of the same name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpSplitCapture.Parser
open TypedArrayBrands (Tokens Reader)
open RegExpSplitBorrow.Parser (assigned fixed)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd)

def receiver : Reader Source
  | .lc :: .rc :: .semi :: xs => some (.empty,xs)
  | .word pattern :: .semi :: xs => do
    return (.literal (← RegExpParts.literal pattern),xs)
  | .lc :: .word "constructor" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: .rc ::
      .comma :: .word "flags" :: .colon :: .lc :: .word "toString" :: .colon ::
      .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .text text :: xs => do
    let .rc :: .rc :: .semi :: tail ← blockEnd xs | none
    return (.converting text,tail)
  | _ => none

def body (base : String) : Sink → Tokens → Option Tokens
  | .flags name,.word a :: .comma :: .word f :: .rp :: .lc ::
      .word target :: .gt :: .word ref :: .semi :: xs => do
    guard (fresh (base :: name :: fixed) a && fresh (a :: base :: name :: fixed) f)
    guard (target = name ∧ ref = f)
    return xs
  | .pair self args,.rp :: .lc :: .word t :: .gt :: .word "this" :: .semi ::
      .word u :: .gt :: .word "arguments" :: .semi :: xs => do
    guard (t = self ∧ u = args)
    return xs
  | _,_ => none

def constructor (base : String) (sink : Sink) : Reader Body
  | .word name :: .dot :: .word "constructor" :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: .rc :: .semi :: xs => do
    guard (name = base)
    let .word "return" :: .word pattern :: tail ← body base sink (← assigned base xs) | none
    let .semi :: rest ← blockEnd tail | none
    return (⟨sink,← RegExpParts.literal pattern⟩,rest)
  | _ => none

end JsProof.Test262.RegExpSplitCapture.Parser
