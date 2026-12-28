import Test262RegExpCountTerms

/-! A single holder or a nonempty sequence of helper calls. Reject
line terminators before postfix ++, including those after a source cut. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpCount
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)
open Values (Datum)
open RegExpCursor.Parser (declaration)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)

def result (count r : String) (held : Option String) : Tokens → Option Row
  | .word "var" :: .word out :: tail => do
    guard (RegExpWord.Parser.fresh (r :: count :: held.toList) out)
    let (row,[]) ← observe r count out held tail | none
    return row
  | _ => none

def named (count : String) : Tokens → Option Program
  | .word "var" :: .word ref :: .gt :: tail => do
    guard (RegExpWord.Parser.fresh [count] ref)
    let (v,tail) ← value count tail
    let ((r,p),tail) ← declaration [count,ref] tail
    let .word obj :: .semi :: xs ← assignment r tail | none
    guard (obj = ref)
    return ⟨count,p,.named ⟨v,← result count r (some ref) xs⟩⟩
  | _ => none

def inlineValue (count : String) (ts : Tokens) : Option Program := do
  let ((r,p),tail) ← declaration [count] ts
  let (v,tail) ← value count (← assignment r tail)
  return ⟨count,p,.inlineObject ⟨v,← result count r none tail⟩⟩

def calls (count out r fn : String) : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | k+1,.word helper :: .lp :: xs => do
    guard (helper = fn)
    let (v,.rp :: .semi :: .word id :: tail) ← literal xs | none
    guard (id = out)
    let (row,tail) ← observe r count out none tail
    return ⟨v,row⟩ :: (← calls count out r fn k tail)
  | _,_ => none

def series (count out : String) (ts : Tokens) : Option Program := do
  guard (RegExpWord.Parser.fresh [count] out)
  let ((r,p),.word "function" :: .word fn :: .lp :: .word param ::
      .rp :: .lc :: xs) ← declaration ["arguments","eval",count,out] ts | none
  guard (RegExpWord.Parser.fresh [count,out,r] fn ∧ RegExpWord.Parser.fresh ["arguments","eval",count,out,r,fn] param)
  let .word arg :: tail ← body count (← assignment r xs) | none
  guard (arg = param)
  let .rc :: .semi :: .word name :: .gt :: .decimal 0 :: xs ← blockEnd tail | none
  guard (name = count)
  let tail ← blockEnd xs
  let rows ← calls count out r fn tail.length tail
  guard (!rows.isEmpty)
  return ⟨count,p,.resets rows⟩

def read : Tokens → Option Program
  | .word "var" :: .word count :: xs => do
    guard (RegExpWord.Parser.fresh ["arguments","eval"] count)
    match xs with
    | .gt :: .decimal 0 :: .semi :: tail => named count tail <|> inlineValue count tail
    | .semi :: .word "var" :: .word out :: .semi :: tail => series count out tail
    | _ => none
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpCount
