import Test262RegExpUnicodeLoopFunctions

/-! An entered branch constructs a pattern from one fresh code unit
between quoted strings. The callback reads the current var before any
increment. The trailing message is pure concatenation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeLoop.Parser
open Values (Text)
open TypedArrayBrands (Tokens Reader)

def suffix : Reader Text
  | .sign false :: .text s :: ts => some (s,ts)
  | ts => some ([],ts)

def argument (n : String) : Reader (Text × Text)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word "RegExp" :: .lp ::
      .text before :: .sign false :: .word value :: ts => do
    guard (value = n)
    let (after,.comma :: .text [117] :: .rp :: .semi :: .rc :: tail) ← suffix ts | none
    return ((before,after),tail)
  | _ => none

def message (n : String) : Tokens → Option Tokens
  | .comma :: .text _ :: .sign false :: .word x :: .sign false :: .text _ ::
      .rp :: .semi :: .rc :: .rc :: tail => if x = n then some tail else none
  | .comma :: .text _ :: .rp :: .semi :: .rc :: .rc :: tail
  | .rp :: .semi :: .rc :: .rc :: tail => some tail
  | _ => none

def inner (fs : Functions) (idx : String) (a b : Nat) : Reader Body
  | .word "var" :: .word s :: .gt :: .word "String" :: .dot ::
      .word "fromCharCode" :: .lp :: .word arg :: .rp :: .semi ::
      .word "if" :: .lp :: ts => do
    guard (localName (idx :: reserved fs) s && arg = idx)
    let (conditions,.rp :: .lc :: tail) ← conjunction fs s ts.length ts | none
    let ((before,after),rest) ← argument s tail
    return (⟨a,b,conditions,before,after⟩,← message s rest)
  | _ => none

def loop (fs : Functions) : Reader Body
  | .word "for" :: .lp :: .word "var" :: .word idx :: .gt :: .decimal a :: .semi ::
      .word test :: .word "<=" :: .decimal b :: .semi :: .question :: .word inc ::
      .rp :: .lc :: ts => do
    guard (localName (reserved fs) idx && test = idx && inc = idx && a ≤ b && b < 128)
    inner fs idx a b ts
  | _ => none

end JsProof.Test262.RegExpUnicodeLoop.Parser
