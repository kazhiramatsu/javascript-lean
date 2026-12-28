import Test262RegExpReplacementRenderingRun

/-! Only the two synchronous, closed replacement programs. Every
statement is consumed. Quoted text is distinct from slash literals.
Only plain, non-Unicode patterns enter the two-renderer comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpReplacementRendering
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens Reader)
open RegExpSetSite (Literal)

def rx (raw : String) : Option Literal := do
  let x ← RegExpModifier.spelling raw
  guard (!x.pattern.isEmpty && x.pattern.all RegExpCell.plain && x.code.all fun c =>
    [103,105,109,115,121].contains c)
  return ⟨x.pattern,x.code⟩

def hidden : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "searchValue" ::
    .comma :: .word "Symbol" :: .dot :: .word "replace" :: .comma ::
    .lc :: .word "value" :: .colon :: .word "undefined" :: .rc :: .rp :: .semi :: ts => some ts
  | _ => none

def assertion : Reader (Values.Text × Values.Text)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "result" ::
    .comma :: .text s :: .comma :: .text msg :: .rp :: .semi :: ts => some ((s,msg),ts)
  | _ => none

def row : Reader Row
  | .word "searchValue" :: .gt :: .word raw :: .semi :: ts => do
    let p ← rx raw
    let .word "result" :: .gt :: .text a :: .dot :: .word "replaceAll" ::
      .lp :: .word "searchValue" :: .comma :: .text b :: .rp :: .semi :: xs ← hidden ts | none
    let ((expected,msg),tail) ← assertion xs
    return (⟨p,a,b,expected,msg⟩,tail)
  | _ => none

def more : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | n+1,ts => do
    let (r,tail) ← row ts
    return r :: (← more n tail)
  | _,_ => none

def bindMethod : Tokens → Option Tokens
  | .word "let" :: .word "oldToString" :: .gt :: .word "replaceValue" ::
    .dot :: .word "toString" :: .dot :: .word "bind" ::
    .lp :: .word "replaceValue" :: .rp :: .semi :: ts => some ts
  | _ => none

def write : Tokens → Option Tokens
  | .word "replaceValue" :: .dot :: .word "toString" :: .gt ::
    .lp :: .rp :: .word "=>" :: .lc :: .word "calls" :: .word "+=" ::
    .decimal 1 :: .semi :: .word "return" :: .word "oldToString" ::
    .lp :: .rp :: .semi :: .rc :: .semi :: ts => some ts
  | _ => none

def useMethod : Reader (Values.Text × Values.Text)
  | .word "let" :: .word "newString" :: .gt :: .text s :: .dot ::
    .word "replace" :: .lp :: .text q :: .comma :: .word "replaceValue" ::
    .rp :: .semi :: ts => some ((s,q),ts)
  | _ => none

def initialChecks : Reader (Values.Text × Nat)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "newString" ::
    .comma :: .text s :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "calls" ::
    .comma :: .decimal n :: .rp :: .semi :: ts => some ((s,n),ts)
  | _ => none

def program : Tokens → Option Program
  | .word "var" :: .word "result" :: .semi :: .word "var" :: .word "searchValue" :: .semi :: ts => do
    let (r,xs) ← row ts
    return .asSearch r (← more 8 xs)
  | .word "let" :: .word "calls" :: .gt :: .decimal 0 :: .semi ::
    .word "let" :: .word "replaceValue" :: .gt :: .word raw :: .semi :: ts => do
    let p ← rx raw
    let ((s,q),ts) ← useMethod (← write (← bindMethod ts))
    let ((actual,count),ts) ← initialChecks ts
    let [.word "assert",.dot,.word "sameValue",.lp,.text b,.dot,.word "replace",.lp,
      .text d,.comma,.word next,.rp,.comma,.text expected,.rp,.semi] := ts | none
    return .asValue ⟨p,s,q,actual,count,b,d,← rx next,expected⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpReplacementRendering
