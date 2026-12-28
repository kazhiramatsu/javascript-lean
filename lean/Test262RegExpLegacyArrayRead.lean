import Test262RegExpLegacyArrayRun
import Test262RegExpUnicodeScan

/-! Complete expected-array programs with explicit comparison of
length, index, input and each element. The diagnostic expression
may use exactly the numeric loop variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.RegExpLegacyArray
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpArrayMessage (Message)
open RegExpArray.Parser (items brand property Names)
open RegExpWord.Parser (fresh)

def message (index : String) : Tokens → Option Message
  | [.rp,.semi,.rc] => some .missing
  | [.comma,.text label,.rp,.semi,.rc] => some (.fixed label)
  | [.comma,.text label,.sign false,.word k,.rp,.semi,.rc] =>
      if k = index then some (.indexed label) else none
  | _ => none

def body (n : Names) (index : String) : Tokens → Option Message
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word left ::
      .lb :: .word l :: .rb :: .comma :: .word right :: .lb :: .word r :: .rb :: xs => do
    guard (n.out = left ∧ n.expected = right ∧ index = l ∧ index = r)
    message index xs
  | _ => none

def loop (n : Names) : Tokens → Option Message
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
      .word test :: .logical .coalesce :: .word source :: .dot :: .word "length" ::
      .semi :: .word update :: .question :: .rp :: .lc :: xs => do
    guard (fresh n.used i ∧ i = test ∧ n.expected = source ∧ update = i)
    body n i xs
  | _ => none

def checks (n : Names) : Tokens → Option (RegExpArray.Expected × Message)
  | .lb :: xs => do
    let (entries,.semi :: .word left :: .dot :: .word "index" :: .gt :: tail) ←
      items xs.length xs | none
    let (idx,.semi :: .word right :: .dot :: .word "input" :: .gt ::
        .text input :: .semi :: xs) ← BoxedMethod.Parser.literal tail | none
    guard (n.expected = left ∧ n.expected = right)
    let (b,tail) ← brand n.out xs
    let tail ← property n "length" tail
    let tail ← property n "index" tail
    let tail ← property n "input" tail
    return (⟨entries,idx,input,b⟩,← loop n tail)
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word result :: .gt :: .word rx :: .dot :: .word "exec" :: .lp ::
    .text s :: .rp :: .semi :: .word "var" :: .word want :: .gt :: ts => do
    guard (fresh [] result && fresh [result] want)
    let lit ← RegExpLegacy.literal rx
    let (expected,msg) ← checks ⟨none,result,want,none⟩ ts
    return ⟨lit,s,expected,msg⟩
  | _ => none
end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpLegacyArray
