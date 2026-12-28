import Test262RegExpGlobalPrintRun

/-! Exact syntax for the print binding and public global descriptors.
The two top-level var names are checked for collisions with the host,
including hoisting across the initial assignment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpGlobalPrint.Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpSyntax (Literal)
open RegExpGlobal (Operand)

def fixedNames := ["print","arguments","eval"]

def enable (rx : String) : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp ::
      .word obj :: .comma :: .text k :: .comma :: .lc :: .word "writable" ::
      .colon :: .word "true" :: .rc :: .rp :: .semi :: xs => do
    guard (rx = obj ∧ Objects.Key.string k = Objects.RegExpFlags.Flag.global.key)
    return xs
  | _ => none

def initial : Reader (String × Literal)
  | .word "Array" :: .dot :: .word "print" :: .gt :: .word "print" :: .semi ::
      .word "var" :: .word rx :: .gt :: .word pat :: .semi :: xs => do
    guard (fresh fixedNames rx)
    return ((rx,← RegExpSyntax.literal pat),← enable rx xs)
  | _ => none

def next (rx : String) : Reader (Literal × RegExpGlobal.Function)
  | .word "var" :: .word count :: .gt :: .decimal 0 :: .semi ::
      .word obj :: .gt :: .word pat :: .semi :: xs => do
    guard (fresh (rx :: fixedNames) count ∧ obj = rx)
    let .word self :: .dot :: .word "exec" :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
        tail ← enable rx xs | none
    guard (self = rx)
    let (body,.semi :: rest) ← RegExpGlobal.Parser.callback tail | none
    guard (body.counter = count)
    return ((← RegExpSyntax.literal pat,body),rest)
  | _ => none

def assign (rx : String) : Reader Operand
  | .word obj :: .dot :: .word "global" :: .gt :: xs => do
    guard (obj = rx)
    let (v,.semi :: tail) ← RegExpGlobal.Parser.operand xs | none
    return (v,tail)
  | _ => none

def call (rx : String) : Reader (Text × Text)
  | .word obj :: xs => do
    guard (obj = rx)
    let .lp :: .text s :: .comma :: .text repl :: .rp :: tail ←
      RegExpProtocol.Parser.computed .replace xs | none
    return ((s,repl),tail)
  | _ => none

end JsProof.Test262.RegExpGlobalPrint.Parser
