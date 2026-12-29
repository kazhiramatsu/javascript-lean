import Test262TemporalMergeSyntax

/-!
Read helper calls as data. An omitted reference ISO day uses the
helper's default of one. Explicit null asks the helper to re-derive it
from a conversion to the first calendar day of the same month.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalMerge
open Objects.Temporal Objects.Temporal.Civil

namespace Parser
open TemporalLex (Reader take word name family string arrow)

def helper : CalendarYear.Kind → String
  | .date => "assertPlainDate"
  | .dateTime | .zoned => "assertPlainDateTime"
  | .yearMonth => "assertPlainYearMonth"

def clockArgs (k : CalendarYear.Kind) (ts : Tokens) : Option (Option Time × Tokens) := do
  if k = .date ∨ k = .yearMonth then return (none,ts)
  let (h,t) ← unsigned (← take [.comma] ts)
  let (m,t) ← unsigned (← take [.comma] t)
  let (s,t) ← unsigned (← take [.comma] t)
  let (ms,t) ← unsigned (← take [.comma] t)
  let (us,t) ← unsigned (← take [.comma] t)
  let (ns,t) ← unsigned (← take [.comma] t)
  return (some ⟨h,m,s,ms,us,ns⟩,t)

def dayArg (k : CalendarYear.Kind) (ts : Tokens) : Option (Option Nat × Tokens) := do
  if k = .yearMonth then return (none,ts)
  let (d,t) ← unsigned (← take [.comma] ts)
  return (some d,t)

def eraArgs (ts : Tokens) : Option (Option Era × Tokens) := do
  let some t := take [.comma] ts | return (none,ts)
  if let some u := take [.word "undefined",.comma,.word "undefined"] t then return (none,u)
  let (a,t) ← name t
  let (n,t) ← number (← take [.comma] t)
  return (some ⟨a,n⟩,t)

def expected (k : CalendarYear.Kind) (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← if k = .zoned then take [.dot,.word "toPlainDateTime",.lp,.rp] ts else some ts
  let (y,t) ← number (← take [.comma] t)
  let (m,t) ← unsigned (← take [.comma] t)
  let (code,t) ← name (← take [.comma] t)
  let (d,t) ← dayArg k t
  let (time,t) ← clockArgs k t
  let (_,t) ← string (← take [.comma] t)
  let (era,t) ← eraArgs t
  let ref := if k = .yearMonth then take [.comma,.word "null"] t else none
  let view := View.mk y m code d time era
  return (⟨view,ref.isSome⟩,← take [.rp,.semi] (ref.getD t))

def first (k : CalendarYear.Kind) (id : String) :=
  take [.word "TemporalHelpers",.dot,.word (helper k),.lp,.word id]

def trial (k : CalendarYear.Kind) (id : String) (ts : Tokens) : Option (Trial × Tokens) := do
  if let some u := first k id ts then
    let (f,t) ← partialBag (← take [.dot,.word "with",.lp] u)
    let (e,t) ← expected k (← take [.comma,.word "options",.rp] t)
    return (.normal f e,t)
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] ts)
  let (f,t) ← partialBag (← take [.word id,.dot,.word "with",.lp] t)
  let (_,t) ← string (← take [.rp,.comma] t)
  return (.throws f,← take [.comma,.rp,.semi] t)

def trials (k : CalendarYear.Kind) (id : String) : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (c,t) ← trial k id ts
    return c :: (← trials k id fuel t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let ((id,k,s,f),t) ← Parser.start ts
  let (initial,t) ← Parser.expected k (← Parser.first k id t)
  let xs ← Parser.trials k id 16 t
  guard (!xs.isEmpty)
  return ⟨s,k,id,f,initial,xs⟩

end JsProof.Test262.TemporalMerge
