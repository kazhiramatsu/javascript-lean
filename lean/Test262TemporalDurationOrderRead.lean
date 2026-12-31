import Test262TemporalDurationOrderRun

/-!
Only accept declarations whose names cannot mask the builtins in use. A third compare argument is accepted only as the unshadowed undefined binding. An optional assertion message must be a string literal.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held Created)
open DurationOrder (resolve Computes)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {x : String}

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalLex.lexAll
open TemporalLex (Reader take word string arrow)

def begins : List Char → List Char → Bool
  | [],_ => true
  | c::cs,h::t => c == h && begins cs t
  | _,[] => false

def localName (id : String) :=
  ["a","b","x","y","d"].contains id ||
    ["duration","dateDuration","days","one","two","dd","td","blank"].any (fun prefixName => begins (bytes prefixName) (bytes id))

def assertionEnd (ts : Tokens) : Option Tokens := do
  if let some t := take [.comma] ts then
    let (_,t) ← string t
    return ← take [.rp,.semi] t
  take [.rp,.semi] ts

def call : Reader (String × String × Bool) := fun ts => do
  let (x,t) ← word (← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp] ts)
  let (y,t) ← word (← take [.comma] t)
  if let some v := take [.rp] t then return ((x,y,false),v)
  return ((x,y,true),← take [.comma,.word "undefined",.rp] t)

def expected : Reader Int := fun ts => do
  if let some t := take [.number 0] ts then return (0,t)
  if let some t := take [.number 1] ts then return (1,t)
  return (-1,← take [.minus,.number 1] ts)

def assertion : Reader Call := fun ts => do
  let (method,t) ← word (← take [.word "assert",.dot] ts)
  let t ← take [.lp] t
  if method = "throws" then
    let t ← arrow (← take [.word "RangeError",.comma,.lp,.rp] t)
    let block := take [.lc] t
    let ((x,y,provided),t) ← call (block.getD t)
    let t ← if block.isSome then take [.semi,.rc] t else some t
    return (⟨x,y,provided,.range⟩,← assertionEnd t)
  guard (method = "sameValue" ∨ method = "notSameValue")
  let ((x,y,provided),t) ← call t
  let (n,t) ← expected (← take [.comma] t)
  return (⟨x,y,provided,.test (method == "sameValue") n⟩,← assertionEnd t)

def statement : Reader Line := fun ts => do
  if let some t := take [.word "const"] ts then
    let (id,t) ← word t
    guard (localName id)
    let (arg,t) ← TemporalConstruct.construct (← take [.eq] t)
    return (.decl id arg,← take [.semi] t)
  let (c,t) ← assertion ts
  return (.assert c,t)

def readLines : Nat → Tokens → Option (List Line)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (row,t) ← statement ts
    return row :: (← readLines n t)

def parse (ts : Tokens) : Option Program := do
  return ⟨← readLines 64 ts⟩

end JsProof.Test262.TemporalDurationOrder
