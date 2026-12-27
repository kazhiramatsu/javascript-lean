import Test262RegExpExecReuseRun
import Test262RegExpExecErrorRead
import Test262StringIterationRead

/-! The same result object and matcher binding are reused across every
observation. The new iterator-result binding is distinct from both.
All identifiers must be fresh. Inputs and checks are fully consumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpExecReuse
abbrev lexAll := RegExpWordScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringIteration.Parser (assertion)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd close)

def entry : Reader (String × Values.Text)
  | .word "var" :: .word result :: .gt :: .lc :: .word "get" :: .text [48] ::
      .lp :: .rp :: .lc :: .word "return" :: .lc :: .word "toString" ::
      .lp :: .rp :: .lc :: .word "return" :: .text text :: rest => do
    let .rc :: tail ← blockEnd rest | none
    let .rc :: .semi :: xs ← blockEnd tail | none
    return ((result,text),xs)
  | _ => none

def handler (ref : String) : Reader String
  | .word "var" :: .word saved :: .semi :: .word "RegExp" :: .dot ::
      .word "prototype" :: .dot :: .word "exec" :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: .word name :: .gt :: .word "this" :: .semi ::
      .word "return" :: .word id :: xs => do
    guard (saved = name ∧ id = ref)
    let .semi :: tail ← blockEnd xs | none
    return (saved,tail)
  | _ => none

def done (out : String) : Reader Bool
  | .word "assert" :: .lp :: .bang :: .word name :: .dot :: .word "done" :: tail => do
    guard (out = name)
    return (false,← close none tail)
  | .word "assert" :: .lp :: .word name :: .dot :: .word "done" :: tail => do
    guard (out = name)
    return (true,← close none tail)
  | _ => none

def pair (out ref : String) : Reader (Bool × Bool) := fun ts => do
  let .word want :: tail ← assertion out "value" ts | none
  guard (want = ref ∨ want = "undefined")
  let (flag,xs) ← done out (← close none tail)
  return ((decide (want = ref),flag),xs)

def row (it ref saved out : String) : Reader Row
  | .word name :: .gt :: .word iter :: .dot :: .word "next" :: .lp :: .rp :: .semi :: xs => do
    guard (name = out ∧ iter = it)
    let (index,tail) ← BoxedMethod.Parser.literal (← assertion saved "lastIndex" xs)
    let ((same,flag),ts) ← pair out ref (← close none tail)
    return (⟨index,same,flag⟩,ts)
  | _ => none

def rows (it ref saved out : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,xs) ← row it ref saved out ts
    return x :: (← rows it ref saved out n xs)

def read (ts : Tokens) : Option Program := do
  let ((it,x),rest) ← RegExpExecError.Parser.beginIterator ts
  let ((ref,text),rest) ← entry rest
  let (saved,.word "var" :: .word out :: tail) ← handler ref rest | none
  guard (fresh [it] ref ∧ fresh [it,ref] saved ∧ fresh [it,ref,saved] out)
  let xs ← rows it ref saved out (tail.length+1) (.word out :: tail)
  guard (!xs.isEmpty)
  return ⟨x,saved,text,xs⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpExecReuse
