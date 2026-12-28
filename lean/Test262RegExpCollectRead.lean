import Test262RegExpCollectRun
import Test262RegExpArrayTerms

/-! All four var declarators and the loop index must be fresh. Both
roles of the append operation and the two different length guards are
checked at their use sites. No aliasing or callback syntax is admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpCollect
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpArray.Parser (Names items property body)
open RegExpCursor.Parser (declaration invoke)
open RegExpWord.Parser (fresh)

def guardTest (matched : String) : Reader (Option Nat)
  | .word "true" :: .rp :: .semi :: tail => some (none,tail)
  | .word obj :: .dot :: .word "length" :: .logical .coalesce ::
      .decimal n :: .rp :: .semi :: tail => do
    guard (obj = matched ∧ n ≤ 128)
    return (some n,tail)
  | _ => none

def push (matched row : String) : Reader (Option Nat)
  | .word "if" :: .lp :: .word cond :: .word "!==" :: .word "null" :: .rp :: .lc ::
      .word obj :: .dot :: .word "push" :: .lp :: .word value :: .lb :: .decimal 0 ::
      .rb :: .rp :: .semi :: .rc :: .word "else" :: .lc :: .word "break" :: .semi ::
      .rc :: .rc :: .word "while" :: .lp :: tail => do
    guard (cond = row ∧ obj = matched ∧ value = row)
    guardTest matched tail
  | _ => none

def checks (n : Names) : Tokens → Option Unit
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
      .word test :: .logical .coalesce :: .word source :: .dot :: .word "length" ::
      .semi :: .word update :: .question :: .rp :: .lc :: xs => do
    guard (fresh n.used i ∧ i = test ∧ n.out = source ∧ update = i)
    let [] ← body n i xs | none
    return ()
  | _ => none

def read (ts : Tokens) : Option Program := do
  let ((r,src),.word "var" :: .word matched :: .gt :: .lb :: .rb :: .semi ::
      .word "var" :: .word expected :: .gt :: .lb :: tail) ← declaration [] ts | none
  guard (fresh [r] matched ∧ fresh [r,matched] expected)
  let (want,.semi :: .word "do" :: .lc :: .word "var" :: .word out :: .gt :: xs) ←
    items tail.length tail | none
  guard (fresh [r,matched,expected] out)
  let ((.exec,s),.semi :: xs) ← invoke r xs | none
  let (bound,xs) ← push matched out xs
  let n := Names.mk (some r) expected matched (some out)
  checks n (← property n "length" xs)
  return ⟨src,want,s,bound⟩

end Parser
def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpCollect
