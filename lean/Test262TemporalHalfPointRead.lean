import Test262TemporalHalfPointProgram

/-!
The total and both for-of statements share receiver, operand and unit.
Only a literal list of rounding modes is accepted. The message admits
exactly the mode binding as the sole template substitution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
open TemporalLex (Reader word string take)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalRound.lexAll

namespace Read

def binding : Reader String := fun ts => do
  let (x,t) ← word ts
  guard (["earlier1","later","earlier2","yearEarlier1","yearEarlier2","yearLater",
    "monthEarlier1","monthEarlier2","monthLater","weekStart","weekLater1","weekLater2",
    "dayStart","dayLater1","dayLater2","hourStart","hourLater1","hourLater2",
    "minStart","minLater1","minLater2","secStart","secLater1","secLater2",
    "msStart","msLater1","msLater2","usStart","usLater1","usLater2"].contains x)
  return (x,t)

def modes : Nat → Reader (List Mode)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← string ts
    let m ← Rounding.readMode x
    guard (x = ascii m.name)
    if let some tail := take [.rb] t then return ([m],tail)
    let (ms,t) ← modes n (← take [.comma] t)
    return (m::ms,t)

def message (back up : Bool) (q : Nat) (u : Measure) : String :=
  let tail := if back then
    (if up then "away from zero" else "toward zero")
  else if up then "up to " ++ toString (q+1) else "down to " ++ toString q
  (if back then "-" else "") ++ toString q ++ ".5 " ++ u.name ++
    "s with ${mode} rounds " ++ tail

def group (left right : String) (u : Measure) (q : Nat) (up : Bool) :
    Reader (Bool × Loop) := fun ts => do
  let (ms,t) ← modes 9 (← take [.word "for",.lp,.word "const",.word "mode",.word "of",.lb] ts)
  let t ← take [.rp,.lc,.word "TemporalHelpers",.dot,.word "assertDuration",.lp,
    .word left,.dot] t
  let (op,t) ← word t
  guard (op = "since" ∨ op = "until")
  let back := op == "since"
  let t ← take [.lp,.word right,.comma,.lc,.word "smallestUnit",.colon,.str (plural u),
    .comma,.word "roundingMode",.colon,.word "mode",.rc,.rp] t
  let (xs,t) ← TemporalText.Read.many 10 t
  let label := TemporalInfinity.mark (message back up q u)
  return ((back,⟨ms,xs⟩),← take [.comma,.word label,.rp,.semi,.rc] t)

def relative (x : String) : Reader Reference := fun ts => do
  if let some t := take [.word x] ts then return (.receiver,t)
  let (s,t) ← string ts
  return (.text s,t)

def compare : Reader Instruction := fun ts => do
  let (l,t) ← binding (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (r,t) ← binding (← take [.dot,.word "until",.lp] t)
  let (unit,t) ← string (← take [.rp,.dot,.word "total",.lp,.lc,.word "unit",.colon] t)
  let u ← Options.unitName unit
  guard (unit = plural u)
  let (ref,t) ← relative l (← take [.comma,.word "relativeTo",.colon] t)
  let ⟨.js (.tenths q 5),_⟩::t ← take [.rc,.rp,.comma] t | none
  let msg := ascii (toString q ++ ".5-" ++ u.name ++ " duration is on a 0.5 boundary")
  let t ← take [.comma,.str msg,.rp,.semi] t
  let ((back,first),t) ← group l r u q false t
  let ((other,second),t) ← group l r u q true t
  guard (back = other)
  return (.compare l r ⟨u,q,ref,back,first,second⟩,t)

def statement : Reader Instruction := fun ts => do
  if let some t := take [.word "const"] ts then
    let (x,t) ← binding t
    let (src,t) ← TemporalSpanSeries.Read.source (← take [.eq] t)
    return (.declare x src,← take [.semi] t)
  compare ts

def statements : Nat → Tokens → Option (List Instruction)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let (s,t) ← statement ts
    return s :: (← statements n t)

def direction : List Instruction → Option Bool
  | .declare .. :: ts => direction ts
  | .compare _ _ x :: _ => some x.since
  | [] => none

end Read

def parse (ts : Tokens) : Option Program := do
  let steps ← Read.statements 64 ts
  let .declare _ s :: _ := steps | none
  return ⟨s.family,← Read.direction steps,steps⟩

end JsProof.Test262.TemporalHalfPoint
