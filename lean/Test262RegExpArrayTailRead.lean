import Test262RegExpArrayTailRun

/-! Reuse capture, loop and offset checks. A second call can only refer
to the retained regexp and the existing result variable. Computed input
is a pristine String call with the standard read-only Math.PI argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpArrayTail
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpArray.Parser (Names items brand property loop call)
open RegExpOffset.Parser (result)
open BoxedMethod.Parser (literal)
open BigIntMethod.Parser (close)
open StringIteration.Parser (assertion)

def input : Reader Input
  | .word "String" :: .lp :: .word "Math" :: .dot :: .word "PI" :: .rp ::
      .semi :: xs => some (.stringPi,xs)
  | .text s :: .semi :: xs => some (.literal s,xs)
  | _ => none

def checks (n : Names) : Reader Expected
  | .gt :: .lb :: xs => do
    let (entries,.semi :: .word left :: .dot :: .word "index" :: .gt :: tail) ←
      items xs.length xs | none
    let (idx,.semi :: .word right :: .dot :: .word "input" :: .gt :: tail) ← literal tail | none
    guard (n.expected = left ∧ n.expected = right)
    let (source,xs) ← input tail
    let (b,tail) ← brand n.out xs
    let tail ← property n "length" tail
    let tail ← property n "index" tail
    let tail ← property n "input" tail
    return (⟨entries,idx,source,b⟩,← loop n tail)
  | _ => none

def following (n : Names) : Tokens → Option (Option Tail)
  | [] => some none
  | .word out :: .gt :: ts => do
    let some r := n.base | none
    guard (out = n.out)
    let ((m,s),.semi :: xs) ← RegExpCursor.Parser.invoke r ts | none
    let (answer,tail) ← result out xs
    let (d,tail) ← literal (← assertion r "lastIndex" tail)
    let [] ← close none tail | none
    return some ⟨m,s,answer,d⟩
  | _ => none

def read (r : Option String) (p : RegExpSyntax.Literal) (out : String) (ts : Tokens) :
    Option Program := do
  guard (fresh r.toList out)
  let (v,.word "var" :: .word expected :: tail) ← call none ts | none
  guard (fresh (out :: r.toList) expected)
  let n := Names.mk r out expected none
  let (x,xs) ← checks n tail
  return ⟨p,v,x,← following n xs⟩

def direct : Tokens → Option Program
  | .word "var" :: .word out :: .gt :: .word name :: ts => do
    read none (← RegExpSyntax.literal name) out ts
  | _ => none

def named (ts : Tokens) : Option Program := do
  let ((r,p),.word "var" :: .word out :: .gt :: .word ref :: tail) ←
    RegExpCursor.Parser.declaration [] ts | none
  guard (r = ref)
  read (some r) p out tail

end Parser
def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let kinds := ts.map Lex.Token.kind
  Parser.direct kinds <|> Parser.named kinds

end JsProof.Test262.RegExpArrayTail
