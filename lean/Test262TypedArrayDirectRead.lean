import Test262TypedArrayDirectSyntax

/-! BigInt vectors use exact signed integers. Source and observed
indices are kept separately. Each write and read in this grammar
must address element zero of the same one-element array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayDirectWrite
open TypedArrayBrands (Tokens Reader)
open TypedArrayDetach.Parser (declaration distinct)
open AccessorScripts.Parser (endAssertion)

namespace Parser

def bigint : Reader Int
  | .bigint n :: xs => some (n,xs)
  | .sign true :: .bigint n :: xs => some (-n,xs)
  | _ => none

def inputs : Nat → Reader (List Int)
  | 0,_ => none
  | n+1,xs => do
    let (x,rest) ← bigint xs
    match rest with
    | .rb :: .semi :: tail => return ([x],tail)
    | .comma :: tail =>
      let (values,tail) ← inputs n tail
      return (x :: values,tail)
    | _ => none

def row (view values : String) : Reader Row
  | .word lhs :: .lb :: .decimal 0 :: .rb :: .gt :: .word input :: .lb ::
      .decimal i :: .rb :: .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word src :: .lb :: .decimal 0 :: .rb :: .comma :: xs => do
    guard (lhs == view && src == view && input == values && decide (i < 64))
    let (expected,tail) ← bigint xs
    return (⟨i,expected⟩,← endAssertion tail)
  | _ => none

def rows (view values : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (next,rest) ← row view values xs
    return next :: (← rows view values n rest)

def series (values : String) (xs : Tokens) : Option Series := do
  let (data,xs) ← inputs 64 xs
  let (view,.word ctor :: .word name :: .lp :: .decimal 1 :: .rp :: .semi :: xs) ←
    declaration xs | none
  guard (distinct [values,view] && ctor == "new")
  guard (name == "BigInt64Array" || name == "BigUint64Array")
  let ops ← rows view values (xs.length+1) xs
  guard (!ops.isEmpty)
  return ⟨name == "BigInt64Array",data,ops⟩

end Parser

def readProgram (ts : Tokens) : Option Program := do
  let (name,xs) ← declaration ts
  match xs with
  | .lb :: rest => return .series (← Parser.series name rest)
  | .word "new" :: .word "ArrayBuffer" :: .lp :: rest =>
    return .growth (← Parser.resizing name rest)
  | _ => return .forward (← Parser.forwarding name xs)

def parse (ts : Lex.Tokens) := readProgram (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayDirectWrite
