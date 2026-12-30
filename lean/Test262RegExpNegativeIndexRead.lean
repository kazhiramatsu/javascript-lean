import Test262RegExpNegativeIndexPower
import Test262RegExpNegativeIndexScan
import Test262RegExpModifierPattern

/-! A closed dense array with no holes. A trailing comma has no
associated iterator step. The four expected values are parsed only
after the literal, subject and complete list of cursor expressions. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpNegativeIndex
open Objects
open Values (Text Number)
open Objects.Compound.Power (Engine Inputs ExactAt)
open TypedArrayBrands (Tokens)

abbrev lexAll := RegExpNegativeIndexScan.lexAll

def exponent : Nat → Option Exponent
  | 32 => some .low
  | 40 => some .high
  | _ => none

def offsets (rev : List Offset) : Tokens → Option (List Offset × Tokens)
  | .rb :: rest => some (rev.reverse,rest)
  | .sign true :: .decimal n :: .comma :: rest => do
    guard (n ≤ 2^53)
    offsets (.constant n :: rev) rest
  | .sign true :: .word "Number" :: .dot :: .word "MAX_VALUE" :: .comma :: rest =>
    offsets (.maximum :: rev) rest
  | .sign true :: .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal 2 ::
      .comma :: .decimal n :: .rp :: .comma :: rest => do
    offsets (.power (← exponent n) .negative :: rev) rest
  | .sign true :: .lp :: .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal 2 ::
      .comma :: .decimal n :: .rp :: .sign false :: .decimal 1 :: .rp :: .comma :: rest => do
    offsets (.power (← exponent n) .nextNegative :: rev) rest
  | .sign true :: .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal 2 ::
      .comma :: .decimal n :: .rp :: .word "*" :: .decimal 2 :: .comma :: rest => do
    offsets (.power (← exponent n) .twiceNegative :: rev) rest
  | _ => none

structure Expected where
  index : Nat
  length : Nat
  matched : Text
  cursor : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  literal : String
  subject : Text
  inputs : List Offset
  expected : Expected
  deriving Repr, Lean.ToExpr

def assertionEnd (pos size : Nat) : Tokens → Option Expected
  | [.word "assert",.dot,.word "sameValue",.lp,.word "result",.lb,.decimal 0,.rb,
      .comma,.text entry,.rp,.semi,
     .word "assert",.dot,.word "sameValue",.lp,.word "pattern",.dot,.word "lastIndex",
      .comma,.decimal cursor,.rp,.semi,.rc] => do
    guard (pos ≤ 2^53 ∧ size ≤ 2^53 ∧ cursor ≤ 2^53)
    return ⟨pos,size,entry,cursor⟩
  | _ => none

def assertions : Tokens → Option Expected
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "result" :: .dot ::
    .word "index" :: .comma :: .decimal pos :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "result" :: .dot ::
    .word "length" :: .comma :: .decimal size :: .rp :: .semi :: rest =>
    assertionEnd pos size rest
  | _ => none

def iteration : Tokens → Option Expected
  | .semi :: .word "for" :: .lp :: .word "var" :: .word "index" :: .word "of" ::
    .word "indices" :: .rp :: .lc ::
    .word "pattern" :: .dot :: .word "lastIndex" :: .gt :: .word "index" :: .semi ::
    .word "var" :: .word "result" :: .gt :: .word "pattern" :: .dot :: .word "exec" ::
    .lp :: .word "string" :: .rp :: .semi :: rest => assertions rest
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word "pattern" :: .gt :: .word lit :: .semi ::
    .word "var" :: .word "string" :: .gt :: .text subj :: .semi ::
    .word "var" :: .word "indices" :: .gt :: .lb :: rest => do
    guard (RegExpModifier.spelling lit).isSome
    let (inputs,tail) ← offsets [] rest
    guard (0 < inputs.length ∧ inputs.length < 2^32)
    return ⟨lit,subj,inputs,← iteration tail⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

def operands : List Offset → List Nat
  | [] => []
  | .power e _ :: xs => e.n :: operands xs
  | _ :: xs => operands xs

end JsProof.Test262.RegExpNegativeIndex
