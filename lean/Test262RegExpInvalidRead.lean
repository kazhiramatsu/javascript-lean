import Test262RegExpInvalidRun
import Test262RegExpWordInput
import Test262RegExpScan
import Test262BigIntMethodRead

/-! No callback parameter, alias or catch binding can replace a
referenced global. Throw's no-line-terminator restriction is enforced
by RegExpScan on either side of a source cut. Both assertion styles
consume the entire Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpInvalid

abbrev lexAll := RegExpScan.lexAll

namespace Parser
open Objects.RegExpFault (Input)
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close blockEnd)
open RegExpWord.Parser (fresh)

def localName := fresh ["RegExp","SyntaxError","Test262Error","assert"]

def input : Reader Input
  | .word "new" :: .word "RegExp" :: .lp :: .text s :: .rp :: ts =>
    some (⟨s,none⟩,ts)
  | .word "new" :: .word "RegExp" :: .lp :: .text s :: .comma :: .text f :: .rp :: ts =>
    some (⟨s,some f⟩,ts)
  | _ => none

def callback : Reader Input
  | .word "var" :: .word name :: .gt :: tail => do
    guard (localName name)
    input tail
  | ts => input ts

def continuation : Reader Route
  | .dot :: .word "exec" :: .lp :: .text s :: .rp :: tail => some (.catchError (some s),tail)
  | ts => some (.catchError none,ts)

def handler : Tokens → Option Unit
  | .rp :: .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word name :: .rp :: .lc ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word ref ::
      .word "instanceof" :: .word "SyntaxError" :: .comma :: .word "true" :: tail => do
    guard (localName name ∧ name = ref)
    let [.rc] ← close none tail | none
    return ()
  | _ => none

def read : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (x,tail) ← callback ts
    let [] ← close none (← blockEnd tail) | none
    return ⟨x,.assertThrows⟩
  | .word "try" :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .sign false :: .lp :: ts => do
    let (x,tail) ← input ts
    let (r,tail) ← continuation tail
    handler tail
    return ⟨x,r⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpInvalid
