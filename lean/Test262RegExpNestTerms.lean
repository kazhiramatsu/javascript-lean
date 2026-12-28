import Test262RegExpNestRun
import Test262RegExpArrayTerms

/-! Recognize two exact append loops and an optional inclusive
push loop. Every operand is checked by role before erasing names.
The capture choice and expected array initializer are independent. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNest.Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)

structure Header where
  s : String
  op : String
  close : String
  pattern : String
  depth : String
  input : Text
  capture : Bool
  n : Nat

def variableText : Reader (String × Text)
  | .word "var" :: .word v :: .gt :: .text value :: .semi :: ts => some ((v,value),ts)
  | _ => none

def mode : Text → Option Bool
  | [40] => some true
  | [40,63,58] => some false
  | _ => none

def header (ts : Tokens) : Option (Header × Tokens) := do
  let ((s,input),ts) ← variableText ts
  let ((op,opening),ts) ← variableText ts
  let ((close,[41]),ts) ← variableText ts | none
  let ((pattern,[]),.word "var" :: .word depth :: .gt :: .decimal n :: .semi :: tail) ←
    variableText ts | none
  return (⟨s,op,close,pattern,depth,input,← mode opening,n⟩,tail)

def append (h : Header) (value : String) : Tokens → Option Tokens
  | .word dest :: .word "+=" :: .word src :: .semi :: rest => do
    guard (dest = h.pattern ∧ src = value)
    return rest
  | _ => none

def loop (h : Header) (i : String) : Tokens → Option Tokens
  | .gt :: .decimal 0 :: .semi :: .word test :: .logical .coalesce :: .word n ::
      .semi :: .word update :: .question :: .rp :: tail => do
    guard (test = i ∧ n = h.depth ∧ update = i)
    return tail
  | _ => none

def pattern (h : Header) : Reader String
  | .word "for" :: .lp :: .word "var" :: .word i :: ts => do
    let head ← append h h.op (← loop h i ts)
    let .word "for" :: .lp :: .word j :: rest ← append h h.s head | none
    guard (j = i)
    return (i,← append h h.close (← loop h i rest))
  | _ => none

def invocation (h : Header) : Reader (String × String × String)
  | .word "var" :: .word rx :: .gt :: .word "new" :: .word "RegExp" :: .lp ::
      .word arg :: .rp :: .semi :: .word "var" :: .word out :: .gt :: .word obj ::
      .dot :: .word "exec" :: .lp :: .word source :: .rp :: .semi ::
      .word "var" :: .word expected :: .gt :: .lb :: ts => do
    guard (arg = h.pattern ∧ rx = obj ∧ source = h.s)
    return ((rx,out,expected),ts)
  | _ => none

def expectation (h : Header) (i expected : String) : Reader Bool
  | .word name :: .rb :: .semi :: tail => do
    guard (name = h.s)
    return (false,tail)
  | .rb :: .semi :: .word "for" :: .lp :: .word "var" :: .word start :: .gt ::
      .decimal 0 :: .semi :: .word test :: .word "<=" :: .word endAt :: .semi ::
      .word advance :: .question :: .rp :: .word arr :: .dot :: .word "push" ::
      .lp :: .word src :: .rp :: .semi :: tail => do
    guard (start = i ∧ test = i ∧ advance = i ∧ endAt = h.depth ∧
      arr = expected ∧ src = h.s)
    return (true,tail)
  | _ => none

end JsProof.Test262.RegExpNest.Parser
