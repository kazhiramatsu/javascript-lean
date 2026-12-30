import Test262TemporalDifferenceEvents
import Test262TemporalInfinityLex
import Test262TemporalTypesArray

/-!
A dense array of nine numeric constructor arguments. The template
must interpolate exactly the arrow's index parameter. Both spread
syntax and the no-line-break restriction before the arrow are lexical
requirements. The calendar argument follows the complete spread.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalBagEvents.Read (binding empty array compare)
open TemporalTypes (Available Walk)
open TemporalBagEvents (State getLabel callLabel)
open TemporalDifferenceEvents (dummy)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

structure Program where
  args : List Nat
  calendar : Text
  expected : Events
  answer : List Literal
  deriving Repr, Lean.ToExpr

def values : Nat → Reader (List Nat)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    let ⟨.js (.number a),_⟩::ts := ts | none
    let (xs,t) ← values n (← if n = 0 then some ts else take [.comma] ts)
    return (a::xs,t)

def parse (ts : Tokens) : Option Program := do
  let (log,t) ← array "expected" (← empty ts)
  let (xs,t) ← values 9 (← take [.lb] (← binding "dateTimeArgs" t))
  let t ← TemporalLex.arrow (← take [.rb,.dot,.word "map",.lp,.lp,.word "value",.comma,
    .word "idx",.rp] t)
  let t ← take [.word "TemporalHelpers",.dot,.word "toPrimitiveObserver",.lp,.word "actual",
    .comma,.word "value",.comma,.word (TemporalInfinity.mark "(argument ${idx})"),.rp,.rp,.semi] t
  let (cal,t) ← string (← take [.word "new",.word "Temporal",.dot,.word "PlainDateTime",.lp,
    .word "#spread",.word "dateTimeArgs",.comma] (← binding "dateTime" t))
  let t ← compare "expected" (← take [.rp,.semi] t)
  let t ← take [.word "TemporalHelpers",.dot,.word "assertPlainDateTime",.lp,.word "dateTime"] t
  let (out,t) ← TemporalText.Read.many 10 t
  let [] ← endTest t | none
  return ⟨xs,cal,log,out⟩

end JsProof.Test262.TemporalConstructorEvents
