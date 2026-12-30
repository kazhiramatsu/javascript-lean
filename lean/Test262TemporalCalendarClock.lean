import Test262TemporalCalendarClockRun

/-!
Read the array, the factory expression and the entire forEach callback.
The asserted property and the normalized calendar are fixed by syntax.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarClock
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendarInput (Route Intrinsics Context)
open TemporalTypes (Bag Clean order scan)
open TemporalFactoryOption (FromFields fields)
open Objects.Temporal.CalendarInput (usesISO)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll
open TemporalLex (take string family)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "tests",.eq,.lb] ts
  let (xs,t) ← TemporalCalendarInput.Read.list string 52 t
  let (f,t) ← family (← take [.semi,.word "const",.word "instance",.eq] t)
  let (xs',t) ← TemporalTypes.Read.literal (← take [.dot,.word "from",.lp] t)
  let t ← TemporalInfinity.Parser.each "arg" (← take [.rp,.semi,.word "tests"] t)
  let t ← take [.word "const",.word "result",.eq,.word "instance",.dot,.word "withCalendar",
    .lp,.word "arg",.rp] t
  let t ← TemporalCalendarInput.Read.result "result" true t
  let [] ← TemporalInfinity.Parser.done t | none
  return ⟨xs,f,xs'⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∀ env : CalendarId.Host, ∃ t, Executed strict env Example.realm
      TemporalCalendarInput.Example.extra 11 p (Example.world p) t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalCalendarClock
