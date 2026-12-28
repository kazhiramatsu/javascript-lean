import Test262RegExpOperandRead
import Test262RegExpExecArgumentsTerms

/-! Expected array declarations and observations. Keep asserted object
identity, loop variable, upper bound and both computed keys distinct.
No initial values of captures are derived from the regexp's source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpArray.Parser
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open BoxedMethod.Parser (literal)
open BigIntMethod.Parser (close)
open RegExpWord.Parser (fresh)
open StringIteration.Parser (assertion)

structure Names where
  base : Option String
  out : String
  expected : String
  hoisted : Option String

def Names.used (n : Names) := n.out :: n.expected :: (n.base.toList ++ n.hoisted.toList)

def items : Nat → Reader (List Datum)
  | _,.rb :: xs => some ([],xs)
  | k+1,ts => do
    let (d,tail) ← literal ts
    match tail with
    | .rb :: xs => return ([d],xs)
    | .comma :: xs =>
      let (rest,tail) ← items k xs
      return (d :: rest,tail)
    | _ => none
  | _,_ => none

def brand (out : String) : Reader (Option Bool)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word id :: .word "instanceof" :: .word "Array" :: .comma :: xs => do
    guard (id = out)
    let (.flag b,tail) ← literal xs | none
    return (some b,← close none tail)
  | xs => some (none,xs)

def property (n : Names) (key : String) (ts : Tokens) : Option Tokens := do
  let .word obj :: .dot :: .word prop :: xs ← assertion n.out key ts | none
  guard (obj = n.expected ∧ prop = key)
  close none xs

def body (n : Names) (index : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word left ::
      .lb :: .word l :: .rb :: .comma :: .word right :: .lb :: .word r :: .rb :: xs => do
    guard (n.out = left ∧ n.expected = right ∧ index = l ∧ index = r)
    let .rc :: tail ← close none xs | none
    return tail
  | _ => none

def loop (n : Names) : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
      .word test :: .logical .coalesce :: .word source :: .dot :: .word "length" ::
      .semi :: .word update :: .question :: .rp :: .lc :: xs => do
    guard (fresh n.used i ∧ i = test ∧ n.expected = source ∧ update = i)
    body n i xs
  | _ => none

def checks (n : Names) : Reader Expected
  | .gt :: .lb :: xs => do
    let (entries,.semi :: .word left :: .dot :: .word "index" :: .gt :: tail) ←
      items xs.length xs | none
    let (idx,.semi :: .word right :: .dot :: .word "input" :: .gt ::
        .text input :: .semi :: xs) ← literal tail | none
    guard (n.expected = left ∧ n.expected = right)
    let (b,tail) ← brand n.out xs
    let tail ← property n "length" tail
    let tail ← property n "index" tail
    let tail ← property n "input" tail
    return (⟨entries,idx,input,b⟩,← loop n tail)
  | _ => none

end JsProof.Test262.RegExpArray.Parser
