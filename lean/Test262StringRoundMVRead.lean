import Test262StringRoundMVForm

/-! Only primitive numeric arguments and side-effect-free literal
expectations. The integer token may also be an exact hexadecimal
value. The extra exact check in RoundMV covers both readings. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringRoundMV
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Datum)

def unsigned (negative : Bool) : Reader RoundMV.Literal
  | .decimal n :: xs => some (⟨negative,n,0⟩,xs)
  | .fraction n e :: xs => some (⟨negative,n,e⟩,xs)
  | _ => none

def literal : Reader RoundMV.Literal
  | .sign neg :: xs => unsigned neg xs
  | xs => unsigned false xs

def expectation : Reader Datum
  | .text s :: tail => some (.text s,tail)
  | .word "true" :: tail => some (.flag true,tail)
  | .word "false" :: tail => some (.flag false,tail)
  | _ => none

def call : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "String" :: .dot ::
      .word "prototype" :: .dot :: .word name :: .dot :: .word "call" :: .lp :: xs => do
    let m ← StringForm.library.method name
    let (input,.rp :: .comma :: xs) ← literal xs | none
    let (expected,rest) ← expectation xs
    let [] ← BigIntMethod.Parser.close none rest | none
    return ⟨m,input,expected⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.call (ts.map Lex.Token.kind)

end JsProof.Test262.StringRoundMV
