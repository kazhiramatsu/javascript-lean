import Test262TemporalDurationExactSumFormula

/-!
Require two initializers, the same operands at the call site and the matching assertion label. Reject any suffix.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExactSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Literal)
open TemporalDurationExcess (Env Context action signs)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (Resolved resolved)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Resolution (Captured Saved field save)
open Objects.Temporal.SubsecondShift (maximum)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm}
open TemporalLex (Reader take word string)

def parse (ts : Tokens) : Option Program := do
  let (keyword,_) ← word ts
  guard (keyword = "let" ∨ keyword = "const")
  let (left,t) ← Read.declare keyword "duration1" ts
  let (right,t) ← Read.declare keyword "duration2" t
  let (src,t) := match Read.init t with
    | none => (none,t)
    | some (src,rest) => (some src,rest)
  let (op,t) ← word (← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp,
    .word "duration1",.dot] t)
  guard (op = "add" ∨ op = "subtract")
  let t ← take [.lp,.word "duration2",.rp,.comma,.number 0,.comma,.number 0,.comma,.number 0,.comma] t
  let (goal,t) ← match src with
    | some x => Read.formula x t
    | none => Read.direct t
  let (label,t) ← string t
  guard (label = ascii ("duration1." ++ op ++ "(duration2)"))
  let [] ← take [.rp,.semi] t | none
  return ⟨left,right,op == "subtract",goal⟩

end JsProof.Test262.TemporalDurationExactSum
