import Test262DataViewConversionSyntax

/-! In the BigInt branch both failure guards are required. They return
from the callback after checking the thrown value. An ill-typed expected
exception or a null setter result is a parsed claim that can fail. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.DataViewConversion
open TypedArrayBrands (Reader Tokens)

namespace Parser

def numeric (c : Context) (column : String) (f : ByteConversions.Field)
    : Reader (Mode × String × Option String) := fun xs => do
  let (prior,xs) := match xs with
    | .word "var" :: .word result :: .semi :: tail => (some result,tail)
    | _ => (none,xs)
  let .word "var" :: .word want :: .gt :: .word source :: .lb :: .word index ::
    .rb :: .semi :: xs := xs | none
  guard (column == source && index == c.index)
  let (result,xs) ← match prior,xs with
    | none,.word "var" :: .word result :: .gt :: tail => some (result,tail)
    | some name,.word result :: .gt :: tail => if result == name then some (result,tail) else none
    | _,_ => none
  return ((.numeric f,result,some want),xs)

def exception (c : Context) (want : String) : Reader Bool
  | .lc :: .word "assert" :: .dot :: .word "throws" :: .lp :: .word ex ::
    .comma :: .lp :: .rp :: .word "=>" :: xs => do
    guard (ex == "TypeError" || ex == "RangeError")
    let xs ← write c xs
    let .word "return" :: .semi :: .rc :: tail ← endAssert c xs | none
    return (ex == want,tail)
  | _ => none

def big (c : Context) : Reader (Mode × String × Option String)
  | .word "if" :: .lp :: .word x :: .equal true false :: .word "undefined" ::
    .rp :: xs => do
    guard (x == c.input)
    let (missing,.word "else" :: .word "if" :: .lp :: .bang :: .word "Number" ::
      .dot :: .word "isInteger" :: .lp :: .word y :: .rp :: .rp :: xs) ←
      exception c "TypeError" xs | none
    guard (y == c.input)
    let (fraction,.word "var" :: .word result :: .gt :: xs) ←
      exception c "RangeError" xs | none
    return ((.big missing fraction,result,none),xs)
  | _ => none

def callback (c : Context) (xs : Tokens) : Option Program := do
  let ((mode,result,want),xs) ← match c.expected with
    | none => big c xs
    | some (column,f) => numeric c column f xs
  guard (names (result :: want.toList ++ c.names))
  let xs ← write c xs
  let xs ← observed c want xs
  let answer ← returned c result xs
  return ⟨c.buffer,c.view,c.size,c.alias,mode,answer⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (c,xs) ← Parser.declarations (ts.map Lex.Token.kind)
  Parser.callback c xs

end JsProof.Test262.DataViewConversion
