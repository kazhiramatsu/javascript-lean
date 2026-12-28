import Test262RegExpEscapeTypeRun

/-! The feature probe must read the same method as every assertion.
Only an ordinary synchronous function with an empty parameter list
and exactly one complete invocation can serve as the callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeType
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def arg : Reader Argument
  | .word "undefined" :: xs => some (.scalar .undef,xs)
  | .word "null" :: xs => some (.scalar .null,xs)
  | .word "true" :: xs => some (.scalar (.flag true),xs)
  | .word "false" :: xs => some (.scalar (.flag false),xs)
  | .decimal n :: xs => if n ≤ 9007199254740991 then some (.scalar (.number (.ofNat n)),xs) else none
  | .bigint n :: xs => some (.scalar (.big n),xs)
  | .text s :: xs => some (.scalar (.text s),xs)
  | .lc :: .rc :: xs => some (.object,xs)
  | .lb :: .rb :: xs => some (.array,xs)
  | .word "new" :: .word "String" :: .lp :: .text s :: .rp :: xs => some (.wrapper s,xs)
  | _ => none

def row : Reader Argument
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word "RegExp" :: .dot ::
      .word "escape" :: .lp :: ts => do
    let (a,.rp :: .semi :: .rc :: rest) ← arg ts | none
    return (a,← close none rest)
  | _ => none

def rows : Nat → Tokens → Option (List Argument)
  | _,[] => some []
  | k+1,ts => do
    let (a,tail) ← row ts
    return a :: (← rows k tail)
  | _,_ => none

def read : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word "RegExp" :: .dot :: .word "escape" :: .comma :: .text tag :: ts => do
    let rest ← close none ts
    guard (!rest.isEmpty)
    return ⟨tag,← rows rest.length rest⟩
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpEscapeType
