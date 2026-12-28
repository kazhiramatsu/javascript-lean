import Test262RegExpEscapeScript

/-! Literal text, bounded fromCharCode calls and previous const
bindings. Only an initialized local may appear as a bare identifier.
The parser checks lexical uniqueness and requires an assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscape
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens Reader)
open RegExpIdentity.Parser (localName)
open BigIntMethod.Parser (close)

def codes : Nat → Reader (List Nat)
  | _ ,.decimal n :: .rp :: xs =>
    if n < 65536 then some ([n],xs) else none
  | k+1,.decimal n :: .comma :: xs => do
    guard (n < 65536)
    let (us,tail) ← codes k xs
    return (n :: us,tail)
  | _,_ => none

def term (used : List String) : Reader Term
  | .text s :: xs => some (.literal s,xs)
  | .word "String" :: .dot :: .word "fromCharCode" :: .lp :: ts => do
    let (us,tail) ← codes ts.length ts
    return (.codes us,tail)
  | .word n :: xs => if used.contains n then some (.ref n,xs) else none
  | _ => none

def assertion (used : List String) : Reader Stmt
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "RegExp" :: .dot :: .word "escape" :: .lp :: ts => do
    let (x,.rp :: .comma :: rest) ← term used ts | none
    let (y,tail) ← term used rest
    return (.same x y,← close none tail)
  | _ => none

def rows (used : List String) (seen : Bool) : Nat → Tokens → Option Program
  | _,[] => if seen then some [] else none
  | fuel+1,.word "const" :: .word n :: .gt :: ts => do
    guard (localName ("String" :: used) n)
    let (x,.semi :: rest) ← term used ts | none
    return .bind n x :: (← rows (n :: used) seen fuel rest)
  | fuel+1,ts => do
    let (x,rest) ← assertion used ts
    return x :: (← rows used true fuel rest)
  | _,_ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.rows [] false ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpEscape
