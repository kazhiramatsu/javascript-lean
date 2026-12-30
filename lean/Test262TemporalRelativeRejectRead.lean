import Test262TemporalRelativeRejectVisit

/-!
Constrain each assertion to the initialized operands and the actual
loop binding. Only a const declaration starting on the following line
permits a missing semicolon after the constructor call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeReject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.RelativeReject (Form fails Denied dispatch)
open TemporalInvalid (Realm Site Live Row Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalLex (Reader word take string arrow)
open TemporalInfinity (mark)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalRound.lexAll

namespace Read

def declaration : Reader (String × Input) := fun ts => do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (["duration","duration1","duration2","instance","instance_1","instance_2",
    "instance1","instance2"].contains name)
  let (input,t) ← TemporalConstruct.construct (← take [.eq] t)
  if let some tail := take [.semi] t then return ((name,input),tail)
  let ⟨.js (.word "const"),true⟩::_ := t | none
  return ((name,input),t)

structure Frame where
  first : String
  second : Option String

def field (x : String) : Tokens → Option Tokens := fun ts => do
  let t ← take [.word "relativeTo"] ts
  if let some rest := take [.colon,.word x] t then return rest
  guard (x = "relativeTo")
  return t

def call (names : Frame) (x : String) (form : Form) : Reader Action := fun ts => do
  let y := names.second.getD names.first
  if let some t := take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",
      .lp,.word names.first,.comma,.word y,.comma,.lc] ts then
    return (⟨.compare,[],form⟩,← take [.rc,.rp] (← field x t))
  guard names.second.isNone
  let (op,t) ← word (← take [.word names.first,.dot] ts)
  guard (op = "round" ∨ op = "total")
  let round := op == "round"
  let k := if round then "largestUnit" else "unit"
  let (unit,t) ← string (← take [.lp,.lc,.word k,.colon] t)
  let t ← field x (← take [.comma] t)
  return (⟨if round then .round else .total,unit,form⟩,← take [.rc,.rp] t)

def message (scope : Bool) : Tokens → Option Tokens := fun ts => do
  if let some t := take [.rp,.semi] ts then return t
  let t ← take [.comma] ts
  if let some (_,tail) := string t then return ← take [.rp,.semi] tail
  guard scope
  let (label,tail) ← word t
  guard (["description",mark "${description} is not a valid calendar ID",
    mark "${description} not allowed in time string"].contains label)
  take [.rp,.semi] tail

def assertion (names : Frame) (x : String) (form : Form) (scope : Bool) :
    Reader Action := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let t ← arrow t
  let block := take [.lc] t
  let (a,t) ← call names x form (block.getD t)
  let t ← if block.isSome then take [.semi,.rc] t else some t
  return (a,← message scope t)

def pairs : Nat → Reader (List Row)
  | 0,_ => none
  | n+1,ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← string (← take [.lb] ts)
    let (label,t) ← string (← take [.comma] t)
    let t ← take [.rb] t
    if let some tail := take [.rb] t then return ([.pair x label],tail)
    let (more,t) ← pairs n (← take [.comma] t)
    return (.pair x label::more,t)

end Read

end JsProof.Test262.TemporalRelativeReject
