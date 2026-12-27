import Test262StringSplitOrderTerms
import Test262StringCallsRead

/-! Consume the entire observation, including the thrower's unreachable
continuation on the try branch. A successful catch proof requires an
exception from split before that continuation can run. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringSplitOrder
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open BigIntMethod.Parser (close blockEnd)

def consume (bs : Bindings) (receiver : Receiver) (target : StringSplit.Target)
    (used : List String) : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: xs => do
    guard (safe name used)
    let ((sep,lim,r),.semi :: rest) ← call bs receiver xs | none
    let .literal wanted ← StringSplit.Parser.observe {} name rest | none
    return ⟨sep,lim,r,target,.fields wanted⟩
  | .word "try" :: .lc :: .word "var" :: .word name :: .gt :: xs => do
    guard (safe name used)
    let ((sep,lim,r),.semi :: .word "Test262Error" :: .dot :: .word "thrower" ::
      .lp :: .text _ :: .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word handler ::
      .rp :: .lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word caught :: .comma :: .text s :: rest) ← call bs receiver xs | none
    guard (safe handler (name :: used) ∧ handler = caught)
    let [.rc] ← close none rest | none
    return ⟨sep,lim,r,target,.caught s⟩
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "Test262Error" :: .comma :: xs => do
    let ((sep,lim,r),ys) ← call bs receiver (← BoxedMethod.Parser.callback xs)
    let [] ← close none (← blockEnd ys) | none
    return ⟨sep,lim,r,target,.error⟩
  | _ => none

def read (ts : Tokens) : Option Program := do
  let (bs,tail) ← objects [] 2 ts
  guard (!bs.isEmpty)
  let names := bs.map Prod.fst
  let (receiver,rest) ← binding names tail
  let id := receiver.map Prod.fst
  let (target,xs) ← StringSplit.Parser.transfer id rest
  consume bs receiver target (id.toList ++ names) xs

end Parser

def parse (ts : Lex.Tokens) := Parser.read (StringCalls.Parser.kinds false ts)

end JsProof.Test262.StringSplitOrder
