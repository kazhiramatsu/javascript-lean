import Test262TemporalCalendarSumRun
import Test262TemporalBinaryDurationLex

/-!
Retain the order of declarations and assertions. Require a consistent arithmetic method, a zero-parameter arrow and the exact RangeError constructor on every path.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CalendarSum (reason Excluded excluded)
open Resolution (save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm}
open TemporalLex (Reader take word string arrow)
open TemporalBinaryDuration.Read (signed)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalBinaryDuration.lexAll

namespace Read

def localName : Reader String := fun ts => do
  let (n,t) ← word ts
  guard (["blank","withYears","withMonths","withWeeks","ok"].contains n)
  return (n,t)

def amounts : Nat → Reader (List Int)
  | 0 => fun _ => none
  | k+1 => fun ts => do
    if let some t := take [.rp] ts then return ([],t)
    let (n,t) ← signed ts
    if let some t := take [.rp] t then return ([n],t)
    let (xs,t) ← amounts k (← take [.comma] t)
    return (n::xs,t)

def declaration : Reader Statement := fun ts => do
  let (name,t) ← localName (← take [.word "const"] ts)
  let t ← take [.eq,.word "new",.word "Temporal",.dot,.word "Duration",.lp] t
  let (ns,t) ← amounts 11 t
  guard (ns.length ≤ 10)
  return (.declaration name ns,← take [.semi] t)

def argument : Reader Argument := fun ts => do
  if let some (s,t) := string ts then return (.iso s,t)
  if let some (name,t) := localName ts then return (.localId name,t)
  let (name,t) ← word (← take [.lc] ts)
  let k ← match name with
    | "years" => some Part.years
    | "months" => some .months
    | "weeks" => some .weeks
    | _ => none
  let (n,t) ← signed (← take [.colon] t)
  return (.record k n,← take [.rc] t)

def attempt (sub : Bool) : Reader Statement := fun ts => do
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts)
  let (name,t) ← localName t
  let op := if sub then "subtract" else "add"
  let (arg,t) ← argument (← take [.dot,.word op,.lp] t)
  let (label,t) ← string (← take [.rp,.comma] t)
  return (.attempt name arg label,← take [.rp,.semi] t)

def body (sub : Bool) : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (s,t) ← declaration ts <|> attempt sub ts
    return s :: (← body sub n t)

end Read

def parse (ts : Tokens) : Option Program := do
  if let some xs := Read.body false 36 ts then return ⟨false,xs⟩
  return ⟨true,← Read.body true 36 ts⟩

end JsProof.Test262.TemporalCalendarSum
