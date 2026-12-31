import Test262TemporalDurationRoundedSumRun
import Test262TemporalDurationExactSumLex

/-!
Recognize the signed Number boundary expression, result binding, two observations and nested comparison. The final call reuses the first method name and the same result binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRoundedSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DurationRoundedSum
open Objects.Temporal.SubsecondShift (maximum)
open Rounding (orient)
open Resolution (field Captured save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
open TemporalRound (Held)
open TemporalRelativeType (point)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {e : Env} {n out : Int} {diff next : Nat} {txt : Text}
open TemporalLex (Reader take word string)
open TemporalDurationExactSum.Read (numeral)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalBinaryDuration.lexAll

namespace Read

def declare (ts : Tokens) : Option Tokens :=
  take [.word "const",.word "d",.eq,.word "new",.word "Temporal",.dot,.word "Duration",.lp,
    .number 0,.comma,.number 0,.comma,.number 0,.comma,.number 0,.comma,
    .number 0,.comma,.number 0,.comma,.number 0,.comma,.number 0,.comma,
    .word "Number",.dot,.word "MAX_SAFE_INTEGER",.comma,.number 0,.rp,.semi] ts

def first (ts : Tokens) : Option ((String × Nat) × Tokens) := do
  let (op,t) ← word (← take [.word "const",.word "result",.eq,.word "d",.dot] ts)
  guard (op = "add" ∨ op = "subtract")
  let t ← take [.lp,.lc,.word "microseconds",.colon,.word "Number",.dot] t
  let t ← take (if op = "subtract" then [.word "MIN_SAFE_INTEGER",.plus]
    else [.word "MAX_SAFE_INTEGER",.minus]) t
  let (diff,t) ← numeral t
  return ((op,diff),← take [.rc,.rp,.semi] t)

def beginAssert := take [.word "assert",.dot,.word "sameValue",.lp]
def finish (message : String) :=
  take [.comma,.str (ascii message),.rp,.semi]

def label := " should not use more precise internal representation than the spec prescribes"

def fields (ts : Tokens) : Option ((Nat × Text) × Tokens) := do
  let (n,t) ← numeral (← take [.word "result",.dot,.word "microseconds",.comma] (← beginAssert ts))
  let t ← finish "microseconds result should have FP precision loss" t
  let t ← take [.word "result",.dot,.word "toString",.lp,.rp,.comma] (← beginAssert t)
  let (text,t) ← string t
  return ((n,text),← finish ("toString()" ++ label) t)

def last (op : String) (ts : Tokens) : Option Nat := do
  let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp,
    .word "result",.dot,.word op,.lp,.lc,.word "microseconds",.colon] (← beginAssert ts)
  let (n,t) ← numeral t
  let t ← take [.rc,.rp,.comma,.word "result",.rp,.comma,.number 0] t
  let [] ← finish ("subsequent " ++ op ++ "()" ++ label) t | none
  return n

end Read

def parse (ts : Tokens) : Option Program := do
  let ((op,diff),t) ← Read.first (← Read.declare ts)
  let ((n,text),t) ← Read.fields t
  return ⟨op == "subtract",diff,← Read.last op t,n,text⟩

end JsProof.Test262.TemporalDurationRoundedSum
