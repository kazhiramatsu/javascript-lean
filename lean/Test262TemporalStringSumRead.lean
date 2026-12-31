import Test262TemporalStringSumRun
import Test262TemporalBinaryDurationLex

/-!
Require the declared receiver, the original result binding, ten positional helper arguments and a matching second method inside assert.throws.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (sum Sum)
open TemporalDurationExcess (action signs adjust Env Context)
open TemporalInvalid (Realm MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalCalendarSum (Converted stringInput)
open TemporalDurationExactSum (Record fields actual usable From create fresh)
open TemporalTypes (Part)
open TemporalBuiltin (Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {s bad : Text} {xs : List Literal}
open TemporalLex (Reader take word string arrow)
open TemporalBinaryDuration.Read (signed)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalBinaryDuration.lexAll

namespace Read

def entry (part : Part) : Reader (Part × TemporalDurationExactSum.Expression) := fun ts => do
  let (n,t) ← signed (← take [.word part.name,.colon] ts)
  return ((part,.simple (.number n)),t)

def receiver : Reader Record := fun ts => do
  let t ← take [.word "const",.word "duration",.eq,.word "Temporal",.dot,.word "Duration",.dot,
    .word "from",.lp,.lc] ts
  let (d,t) ← entry .days t
  let t ← take [.comma] t
  let (hours,t) ← match entry .hours t with
    | none => some ([],t)
    | some (h,t) => do pure ([h],← take [.comma] t)
  let (m,t) ← entry .minutes t
  return (d :: hours ++ [m],← take [.rc,.rp,.semi] t)

def method : Reader (String × Text) := fun ts => do
  let (op,t) ← word (← take [.word "duration",.dot] ts)
  guard (op = "add" ∨ op = "subtract")
  let (s,t) ← string (← take [.lp] t)
  return ((op,s),← take [.rp] t)

def fields : Nat → Reader (List Literal)
  | 0 => fun ts => some ([],ts)
  | k+1 => fun ts => do
    let (n,t) ← signed ts
    let (xs,t) ← fields k (← take [.comma] t)
    return (.integer n :: xs,t)

def helper : Reader (List Literal) := fun ts => do
  let (xs,t) ← fields 10 (← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp,
    .word "result",.comma] ts)
  return (xs,← take [.str (ascii "String argument should be supported"),.rp,.semi] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (input,t) ← Read.receiver ts
  let ((op,arg),t) ← Read.method (← take [.word "const",.word "result",.eq] t)
  let (xs,t) ← Read.helper (← take [.semi] t)
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t)
  let ((again,bad),t) ← Read.method t
  guard (op = again)
  let [] ← take [.comma,.str (ascii "Invalid string argument should throw"),.rp,.semi] t | none
  return ⟨input,op == "subtract",arg,xs,bad⟩

end JsProof.Test262.TemporalStringSum
