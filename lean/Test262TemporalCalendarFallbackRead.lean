import Test262TemporalCalendarFallbackEntry

/-!
Parse the two arrows in order. Require the declared constant as a
shorthand property at the end of the literal. Use the Temporal ISO
grammar to extract the calendar annotation for the second call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarFallback
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take word family string arrow endTest Reader)

def fields : Nat → Reader (List (String × Literal))
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.word "calendar",.rc] ts then return ([],t)
    let (k,t) ← word ts
    guard (["year","month","day","hour","minute","timeZone"].contains k)
    let (x,t) ← TemporalConstruct.literal (← take [.colon] t)
    guard x.safe
    let (more,t) ← fields n (← take [.comma] t)
    return ((k,x)::more,t)

def call (ts : Tokens) : Option (Family × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let (f,t) ← family (← arrow t)
  return (f,← take [.dot,.word "from",.lp] t)

def finish (ts : Tokens) : Option Tokens := do
  endTest (← take [.rp] ts)

def parse (ts : Tokens) : Option Program := do
  let (id,t) ← string (← take [.word "const",.word "calendar",.eq] ts)
  let (a,t) ← call (← take [.semi] t)
  let (xs,t) ← fields 12 (← take [.lc] t)
  let (b,t) ← call (← finish t)
  guard (a = b)
  let (x,t) ← string t
  let [] ← finish t | none
  return ⟨a,id,xs,x⟩

def check (p : Program) :=
  acceptsCalendar p.kind && p.site.target.admitted && distinguishes p.name &&
    match TemporalAlias.readString p.kind p.annotated with
    | none => false
    | some q => decide (q.raw = p.name)

end JsProof.Test262.TemporalCalendarFallback
