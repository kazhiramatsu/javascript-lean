import Test262RegExpHintRun

/-! A symbol-keyed conversion method with one formal records only
that formal. Ordinary result fields here exclude named groups. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpHint
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpCallback.Parser (fixed)
open BigIntMethod.Parser (close blockEnd)
open RegExpGroups.Parser (matcher post)
open BoxedMethod.Parser (literal)

def method (name out : String) : Tokens → Option Tokens
  | .word receiver :: .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb ::
      .gt :: .word "function" :: .lp :: .word param :: .rp :: .lc ::
      .word target :: .gt :: .word value :: xs => do
    guard (name = receiver ∧ out = target ∧ value = param ∧ fresh (name :: out :: fixed) param)
    let .semi :: tail ← blockEnd xs | none
    return tail
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .lc :: .rc :: .semi ::
      .word "var" :: .word out :: .semi :: xs => do
    guard (fresh fixed name ∧ fresh (name :: fixed) out)
    let ((rx,pat,fields),xs) ← matcher name (← method name out xs)
    guard (rx ≠ out ∧ fields.all (fun x => decide (x.1 ≠ Objects.RegExpUnit.groupsKey)))
    let (p,tail) ← RegExpResult.Parser.probe rx xs
    let (want,last) ← literal (← post out tail)
    let [] ← close none last | none
    return ⟨name,out,pat,fields,p,want⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpHint
