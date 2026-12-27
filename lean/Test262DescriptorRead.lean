import Test262DescriptorExpression

/-! A complete positive Script requires all statements to parse. The
TypeError assertion catches only execution of the supplied callback. The
enumeration form records a flag and leaves the final loop binding in scope. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

namespace Parser

private def endCall : Tokens → Option Tokens
  | [.rp] => some []
  | .rp :: .semi :: xs => some xs
  | _ => none

private def finish : Tokens → Option Tokens
  | .comma :: .text _ :: tail => endCall tail
  | xs => endCall xs

private def throws (range : Bool) : Reader Statement
  | .word "function" :: .lp :: .rp :: .lc :: xs
  | .lp :: .rp :: .question :: .lc :: xs => do
    let (a,rest) ← action xs
    match rest with
    | .semi :: .rc :: tail | .rc :: tail => return (.invocation range a,← finish tail)
    | _ => none
  | _ => none

private def assertion : Reader Statement
  | .lp :: xs => do
    let (condition,tail) ← expr xs
    return (.check condition,← finish tail)
  | .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma :: xs => throws false xs
  | .dot :: .word "throws" :: .lp :: .word "RangeError" :: .comma :: xs => throws true xs
  | .dot :: .word check :: .lp :: xs => do
    guard (check == "sameValue" || check == "notSameValue")
    let (left,.comma :: more) ← expr xs | none
    let (right,tail) ← expr more
    return (.same (check == "notSameValue") left right,← finish tail)
  | _ => none

private def verify (xs : Tokens) : Option (Statement × Tokens) := do
  let (obj,.comma :: more) ← expr xs | none
  let (key,.comma :: next) ← expr more | none
  let (expected,tail) ← expr next
  match tail with
  | .comma :: .lc :: .word "restore" :: .colon :: .word "true" :: .rc :: rest =>
    return (.verify obj key expected true,← endCall rest)
  | _ => return (.verify obj key expected false,← endCall tail)

private def testName (name : String) : Reader Text
  | .word id :: .gt :: .gt :: .gt :: .text s :: .rp :: .lc :: xs
  | .text s :: .gt :: .gt :: .gt :: .word id :: .rp :: .lc :: xs => do
    guard (id == name)
    return (s,xs)
  | _ => none

private def enumerate (x obj : String) : Reader Statement
  | .word "if" :: .lp :: xs => do
    guard (localName x && localName obj && x != obj)
    let (k,.word flag :: .gt :: .word "true" :: .semi :: .rc :: .rc :: rest) ← testName x xs | none
    guard (localName flag && flag != x && flag != obj)
    return (.enumerate x obj k flag,rest)
  | _ => none

-- A guarded error check accepts only an instanceof TypeError guard.
-- If the protected action returns normally, an explicit throw creates
-- a Test262Error, which fails that guard. Without the throw, the catch
-- is skipped and the normal state is preserved.
private def expectedTypeError (name : String) : Reader Unit
  | .word "if" :: .lp :: .bang :: .lp :: .word e :: .word "instanceof" ::
    .word "TypeError" :: .rp :: .rp :: .lc :: .word "throw" :: .word "new" ::
    .word "Test262Error" :: .lp :: .text _ :: .sign false :: .word again ::
    .rp :: .semi :: .rc :: .rc :: tail => do
    guard (e == name && again == name)
    return ((),tail)
  | .word "assert" :: .lp :: .word e :: .word "instanceof" :: .word "TypeError" ::
    .rp :: .semi :: .rc :: tail => do
    guard (e == name)
    return ((),tail)
  | _ => none

private def protectedAction (xs : Tokens) : Option (Statement × Tokens) := do
  let (a,.semi :: tail) ← action xs | none
  let (requireThrow,after) := match tail with
    | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ ::
      .rp :: .semi :: rest => (true,rest)
    | rest => (false,rest)
  let .rc :: .word "catch" :: .lp :: .word x :: .rp :: .lc :: body := after | none
  guard (localName x)
  let (_,rest) ← expectedTypeError x body
  return (.caught requireThrow a,rest)

def statement : Reader Statement
  | .word "try" :: .lc :: xs => protectedAction xs
  | .word "assert" :: xs => assertion xs
  | .word "verifyProperty" :: .lp :: xs => verify xs
  | .word "for" :: .lp :: .word "var" :: .word x :: .word "in" :: .word obj ::
    .rp :: .lc :: xs => enumerate x obj xs
  | .word "var" :: .word x :: .semi :: xs => do
    guard (localName x)
    return (.declare x none,xs)
  | .word "var" :: .word x :: .gt :: xs => do
    guard (localName x)
    let (v,.semi :: rest) ← expr xs | none
    return (.declare x (some v),rest)
  | .word x :: .gt :: xs => do
    guard (localName x)
    let (v,.semi :: rest) ← expr xs | none
    return (.assign x v,rest)
  | xs => do
    let (a,rest) ← action xs
    match rest with
    | [] => return (.act a,[])
    | .semi :: tail => return (.act a,tail)
    | _ => none

def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, xs => do
    let (s,rest) ← statement xs
    return s :: (← statements n rest)

end Parser

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (contiguous ts)
  Parser.statements ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.DescriptorScripts
