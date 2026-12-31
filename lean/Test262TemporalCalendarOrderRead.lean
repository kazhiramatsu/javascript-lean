import Test262TemporalCalendarOrderRun

/-!
Single-scope scripts permit a relativeTo shorthand bound once, or the date expression directly in a fresh object. Require the closing brace and both calls to end before the assertion message.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration)
open TemporalRound (Point Held Created)
open TemporalDurationOrder (Names Agrees Expect find realmKey)
open TemporalPrecision (Bag Seen)
open CalendarOrder (compareAt Compared)
open GeneratorMeta (V key ascii unpack)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {day : Date} {x : String} {s : Text}
variable {bound : Option Date} {varId : Option ObjectId}
  {ref : Reference} {table : Names Duration} {env : Names ObjectId}

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalLex.lexAll
open TemporalLex (Reader take word string)
open TemporalDurationOrder (expected assertionEnd localName)

def dateSource : Reader Source := fun ts => do
  if let some t := take [.word "Temporal",.dot,.word "PlainDate",.dot,.word "from",.lp] ts then
    let (s,t) ← string t
    return (.fromString s,← take [.rp] t)
  let (arg,t) ← TemporalConstruct.construct ts
  return (.construct arg,t)

def reference : Reader Reference := fun ts => do
  let t ← take [.lc,.word "relativeTo"] ts
  if let some u := take [.rc] t then return (.localDate,u)
  let (src,t) ← dateSource (← take [.colon] t)
  return (.inline src,← take [.rc] t)

def call : Reader (Pair × Option Reference) := fun ts => do
  let (x,t) ← word (← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp] ts)
  let (y,t) ← word (← take [.comma] t)
  if let some u := take [.rp] t then return ((⟨x,y⟩,none),u)
  let (ref,t) ← reference (← take [.comma] t)
  return ((⟨x,y⟩,some ref),← take [.rp] t)

def value : Reader Test := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let before := expected t
  let t ← match before with
    | some (_,u) => take [.comma] u
    | none => some t
  let ((pair,ref),t) ← call t
  let (n,t) ← match before with
    | some (n,_) => some (n,t)
    | none => expected (← take [.comma] t)
  let result := match ref with
    | none => Test.plain ⟨pair.left,pair.right,false,.test true n⟩ before.isSome
    | some r => Test.relative ⟨pair,r,before.isSome,n⟩
  return (result,← assertionEnd t)

def statement : Reader Step := fun ts => do
  if let some t := take [.word "const"] ts then
    let (id,t) ← word t
    let t ← take [.eq] t
    if id = "relativeTo" then
      let (src,t) ← dateSource t
      return (.anchor src,← take [.semi] t)
    guard (localName id)
    let (arg,t) ← TemporalConstruct.construct t
    return (.bind id arg,← take [.semi] t)
  if let some (q,t) := value ts then return (.check q,t)
  let (c,t) ← TemporalDurationOrder.assertion ts
  return (.check (.plain c false),t)

def readLines : Nat → Tokens → Option (List Step)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (row,t) ← statement ts
    return row :: (← readLines n t)

def parse (ts : Tokens) : Option Program := do
  return ⟨← readLines 64 ts⟩

end JsProof.Test262.TemporalCalendarOrder
