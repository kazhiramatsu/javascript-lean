import Test262RegExpCountRun

/-! The returned primitive is either a literal or the single immutable
parameter of the reset helper. Every counter and result identifier is
bound explicitly. Mismatched valueOf receivers are rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14500
namespace JsProof.Test262.RegExpCount.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Datum)
open BigIntMethod.Parser (blockEnd close)
open BoxedMethod.Parser (literal)
open StringIteration.Parser (assertion)
open RegExpMatchSnapshot.Parser (index)
open RegExpCursor (Expected)

def body (count : String) : Tokens → Option Tokens
  | .lc :: .word "valueOf" :: .colon :: .word "function" :: .lp :: .rp ::
      .lc :: .word name :: .question :: .semi :: .word "return" :: xs => do
    guard (name = count)
    return xs
  | _ => none

def value (count : String) (ts : Tokens) : Option (Datum × Tokens) := do
  let (d,xs) ← literal (← body count ts)
  let .rc :: .semi :: rest ← blockEnd xs | none
  return (d,rest)

def assignment (r : String) : Tokens → Option Tokens
  | .word name :: .dot :: .word "lastIndex" :: .gt :: xs => do
    guard (r = name)
    return xs
  | _ => none

def direct (out : String) : Reader Expected
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .comma :: xs => do
    guard (out = name)
    let (d,tail) ← literal xs
    return (.value d,← close none tail)
  | _ => none

def array (out : String) (ts : Tokens) : Option (Expected × Tokens) := do
  let tail ← match ts with
    | .word "assert" :: .dot :: .word "notSameValue" :: .lp ::
        .word name :: .comma :: .word "null" :: tail => do
      guard (out = name)
      close none tail
    | xs => some xs
  let (len,xs) ← literal (← assertion out "length" tail)
  let (element,tail) ← literal (← index out 0 (← close none xs))
  return (.array len element,← close none tail)

def last (held : Option String) : Reader Last
  | .word id :: tail => do
    guard (held = some id)
    return (.identity,tail)
  | ts => do
    let (d,tail) ← literal ts
    return (.offset d,tail)

def observe (r count out : String) (held : Option String) : Reader Row
  | .gt :: .word src :: .dot :: .word "exec" :: .lp :: .text input :: .rp :: .semi :: xs => do
    guard (src = r)
    let (result,tail) ← direct out xs <|> array out xs
    let (endValue,xs) ← last held (← assertion r "lastIndex" tail)
    let .word "assert" :: .dot :: .word "sameValue" :: .lp ::
        .word id :: .comma :: rest ← close none xs | none
    guard (id = count)
    let (calls,tail) ← literal rest
    return (⟨input,result,endValue,calls⟩,← close none tail)
  | _ => none

end JsProof.Test262.RegExpCount.Parser
