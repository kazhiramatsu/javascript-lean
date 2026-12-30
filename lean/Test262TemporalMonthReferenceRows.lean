import Test262TemporalMonthReferenceCreate

/-!
Read complete rows and retain the presence of the final comma.
Invalid codes are ordinary syntactically valid month strings and are
parsed independently for each overflow setting.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthReference
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthReference
open TemporalMonthBound (Mode site)
open TemporalLunarPair (Row Overflow)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take string)
open TemporalMerge.Parser (number unsigned monthCode)
open TemporalLunarPair (setup throwing rejecting excess)

def beginTable (ts : Tokens) : Option ((Civil.System × Bool) × Tokens) := do
  if let some (s,t) := setup (Layout.name true) ts then return ((s,true),t)
  let (s,t) ← setup (Layout.name false) ts
  return ((s,false),t)

def element (ts : Tokens) : Option ((Row × Bool) × Tokens) := do
  let (y,t) ← number (← take [.lc,.word "year",.colon] ts)
  let (m,t) ← unsigned (← take [.comma,.word "month",.colon] t)
  let (c,t) ← monthCode (← take [.comma,.word "monthCode",.colon] t)
  let (d,t) ← unsigned (← take [.comma,.word "day",.colon] t)
  let (r,t) ← number (← take [.comma,.word "referenceYear",.colon] t)
  let t ← take [.rc] t
  let x : Row := ⟨y,m,c,d,r,none⟩
  if let some u := take [.comma] t then return ((x,true),u)
  return ((x,false),t)

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | fuel+1 => fun t => do
    let some ((x,comma),u) := element t | return ([],t)
    if !comma then return ([x],u)
    let (xs,v) ← rows fuel u
    return (x::xs,v)

def invalid (reject : Bool) : Reader Code := fun ts => do
  let t ← TemporalMonthBound.start ts
  let (str,t) ← string (← take [.word "monthCode",.colon] t)
  let c ← TemporalMonthBound.decode str
  let t ← take [.comma,.word "day",.colon,.number 1,.comma,.word "calendar",.rc] t
  if reject then return (c,← rejecting t)
  return (c,← take [.rp,.semi,.rc,.rp,.semi] t)

def pair (ts : Tokens) : Option ((Code × Code) × Tokens) := do
  let (a,t) ← invalid true ts
  let (b,t) ← invalid false t
  return ((a,b),t)

end JsProof.Test262.TemporalMonthReference
