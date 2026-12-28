import Test262RegExpOffsetRun

/-! One declaration of a result variable, followed by any number of
reassignments. Both the result and the associated lastIndex assertion
must refer to these same bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpOffset
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open Values (Datum)
open TypedArrayBrands (Reader Tokens)
open RegExpCursor.Parser (invoke declaration)
open BoxedMethod.Parser (literal)
open StringIteration.Parser (assertion)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (close)

def assign (r : String) : Reader Datum
  | .word ref :: .dot :: .word "lastIndex" :: .gt :: xs => do
    guard (ref = r)
    let (d,.semi :: tail) ← literal xs | none
    return (d,tail)
  | _ => none

def result (out : String) : Reader Expected
  | .word "assert" :: .lp :: .bang :: .bang :: .word name :: xs => do
    guard (out = name)
    return (.truth true,← close none xs)
  | .word "assert" :: .lp :: .bang :: .word name :: xs => do
    guard (out = name)
    return (.truth false,← close none xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word name :: .lb :: .decimal n :: .rb :: .comma :: xs => do
    guard (out = name ∧ n < Objects.Arrays.maxLength)
    let (d,tail) ← literal xs
    return (.indexed n d,← close none tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word name :: .comma :: xs => do
    guard (out = name)
    let (d,tail) ← literal xs
    return (.same d,← close none tail)
  | _ => none

def row (r out : String) (d : Datum) (ts : Tokens) : Option (Row × Tokens) := do
  let ((m,s),.semi :: xs) ← invoke r ts | none
  let (answer,tail) ← result out xs
  let (index,rest) ← literal (← assertion r "lastIndex" tail)
  return (⟨d,m,s,answer,index⟩,← close none rest)

def more (r out : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | fuel+1,ts => do
    let (d,.word ref :: .gt :: xs) ← assign r ts | none
    guard (ref = out)
    let (x,tail) ← row r out d xs
    return x :: (← more r out fuel tail)
  | _,_ => none

def read (ts : Tokens) : Option Program := do
  let ((r,p),tail) ← declaration [] ts
  let (d,.word "var" :: .word out :: .gt :: xs) ← assign r tail | none
  guard (fresh [r] out)
  let (x,rest) ← row r out d xs
  return ⟨p,x :: (← more r out rest.length rest)⟩

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpOffset
