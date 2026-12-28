import Test262RegExpLiteralTerms

/-! The literal reader is a parameter. The caller may substitute a
wider grammar with its own execution proof. A real undefined argument
and an omitted argument both supply undefined to exec or test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpLiteral
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpCursor (Method method)

def params (b : Binding) : Reader Datum
  | .rp :: ts => some (.undef,ts)
  | ts => do
    let (d,.rp :: tail) ← datum b ts | none
    return (d,tail)

def invoke {α : Type} (read : String → Option α) (b : Binding) : Reader (α × Method × Datum)
  | .word pat :: .dot :: .word m :: .lp :: ts
  | .lp :: .word pat :: .rp :: .dot :: .word m :: .lp :: ts => do
    let p ← read pat
    let (d,ts) ← params b ts
    return ((p,← method m,d),ts)
  | _ => none

def finish (b : Binding) (out : String) : Tokens → Option Goal
  | .semi :: ts => assertion b out ts <|> array b out ts
  | ts => do
    let (k,tail) ← field ts
    afterField b out k tail

def read {α β : Type} (literal : String → Option α) (make : α → Call → β)
    (b : Binding) : Tokens → Option β
  | .word "var" :: .word out :: .gt :: ts => do
    guard (fresh (names b) out)
    let ((p,m,d),tail) ← invoke literal b ts
    return make p ⟨m,d,← finish b out tail⟩
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let ((p,m,d),tail) ← invoke literal b ts
    let goal ← match field tail with
      | some (k,rest) => compare b (some k) rest
      | none => compare b none tail
    return make p ⟨m,d,goal⟩
  | .word "assert" :: .lp :: .bang :: ts => do
    let ((p,m,d),tail) ← invoke literal b ts
    endCall tail
    return make p ⟨m,d,.negated⟩
  | .word "assert" :: .lp :: ts => do
    let ((p,m,d),tail) ← invoke literal b ts
    endCall tail
    return make p ⟨m,d,.same (.flag true)⟩
  | _ => none

def parseWith {α β : Type} (literal : String → Option α) (make : α → Call → β)
    (ts : Lex.Tokens) : Option β := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let (b,tail) ← declare (ts.map Lex.Token.kind)
  read literal make b tail

end Parser

def parse := Parser.parseWith RegExpSyntax.literal Program.mk

end JsProof.Test262.RegExpLiteral
