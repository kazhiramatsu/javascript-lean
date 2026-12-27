import Test262RegExpExecArgumentsTerms

/-! A list of held one-element arrays is followed by one null result.
Every call is observed in source order. In particular a test cannot
provide the subject by writing its expected argument into the model. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpExecArguments
abbrev lexAll := RegExpWordScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open BoxedMethod.Parser (literal)
open RegExpWord.Parser (fresh)
open StringIteration.Parser (assertion)
open RegExpExecReuse.Parser (pair)

def entry (n : Names) : Reader (Option Values.Text)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word args :: .lb ::
      .decimal 0 :: .rb :: .comma :: rest => do
    guard (args = n.slots.args)
    match rest with
    | .word name :: tail =>
      guard (name = n.subject)
      return (none,← close none tail)
    | .text text :: tail => return (some text,← close none tail)
    | _ => none
  | _ => none

def count (n : Names) : Reader Values.Datum
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .comma :: rest => do
    guard (id = n.slots.count)
    let (d,tail) ← literal rest
    return (d,← close none tail)
  | _ => none

def call (n : Names) (out ref : String) (a : Option Values.Text) : Reader Row
  | .word result :: .gt :: .word fn :: .lp :: .word name :: .rp :: .semi :: tail => do
    guard (result = out ∧ fn = n.helper ∧ name = ref)
    let ((same,flag),tail) ← pair out (if a.isSome then ref else "undefined") tail
    let (len,tail) ← literal (← assertion n.slots.args "length" tail)
    let (actual,tail) ← entry n (← close none tail)
    let (calls,tail) ← count n tail
    return (⟨a,same,flag,len,actual,calls⟩,tail)
  | _ => none

def localArray (used : List String) : Reader (String × Values.Text)
  | .word "var" :: .word name :: .gt :: .lb :: .text text :: .rb :: .semi :: tail => do
    guard (fresh used name)
    return ((name,text),tail)
  | _ => none

def rows (n : Names) (out : String) : Nat → List String → Tokens → Option (List Row)
  | 0,_,_ => none
  | k+1,used,ts => do
    if let some ((name,text),tail) := localArray used ts then
      let (x,xs) ← call n out name (some text) tail
      return x :: (← rows n out k (name :: used) xs)
    let (last,[]) ← call n out "null" none ts | none
    return [last]

def read (ts : Tokens) : Option Program := do
  let (n,tail) ← before ts
  let ((ref,text),.word "var" :: .word out :: rest) ← localArray n.used (← helper n tail)
    | none
  guard (fresh (ref :: n.used) out)
  let (x,xs) ← call n out ref (some text) (.word out :: rest)
  let ys ← rows n out xs.length (out :: ref :: n.used) xs
  return ⟨n.input,n.slots,x :: ys⟩

end Parser

def parse (ts : Lex.Tokens) := do
  guard (ts.all Parser.permitted)
  Parser.read (Parser.kinds false ts)

end JsProof.Test262.RegExpExecArguments
