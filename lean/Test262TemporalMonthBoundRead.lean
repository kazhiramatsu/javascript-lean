import Test262TemporalMonthBoundSyntax

/-!
The only substitution in the three diagnostic templates reads the
constant calendar binding. Both argument objects and each complete
callback must match before a request can be issued.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthBound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric allRead)
open Objects.Intl
open GeneratorMeta (ascii key)
open TemporalLex (Reader take arrow name string)

def request (mode : Mode) (ts : Tokens) : Option (Code × Tokens) := do
  let (str,t) ← string (← take [.word "calendar",.comma,.word "monthCode",.colon] (← start ts))
  let c ← decode str
  let t ← options mode (← take [.comma,.word "day",.colon,.number 1,.rc] t)
  let msg := TemporalInfinity.mark (message mode c "${calendar}")
  return (c,← take [.rp,.semi,.rc,.comma,.word msg,.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (calendar,t) ← name (← take [.word "const",.word "calendar",.eq] ts)
  let s ← Civil.ofName calendar
  guard (calendar = s.name)
  let (a,t) ← request .implicit (← take [.semi] t)
  let (b,t) ← request .constrain t
  let (c,[]) ← request .reject t | none
  return ⟨s,a,b,c⟩

end JsProof.Test262.TemporalMonthBound
