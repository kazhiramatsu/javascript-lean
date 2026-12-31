import Test262IntlTemporalStyleState

/-!
All 24 style settings under the specified en-US locale model.
The input changes no host state after its slot is created. Each
formatter is constructed anew with a fresh receiver and captured
method, including calls expected to throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalStyle
open Values (Text Number)
open Objects


open Intl.TemporalStyle
open Intl.DatePlain (Shape)
open Intl.Options (ascii)

structure Passed (p : Program) : Prop where
  sourceHints : Supplied p
  validated : (input p.shape).Valid (value p.shape)
  exactArguments : ∀ x ∈ args p.shape, x.Exact
  calendarSlot : selectedCalendar p.shape = some (calendar p.shape)
  registered : Temporal.CalendarId.known (calendar p.shape) = true
  partialMatches : partialCalendar p.shape = true → calendar p.shape = ascii "gregory"
  construction : Built p.shape
  civilReading : Intl.TemporalOverlap.wall (value p.shape) = some (civil p.shape)
  epoch : ns p.shape / 1000000 = Intl.DatePrimitive.millis (civil p.shape)
  precedence : Executed p.shape [] (sequence p.shape)
  exhaustive : ∀ request, request ∈ sequence p.shape
  measured : counts p.shape (sequence p.shape) = size p.shape

theorem verified {p} (ok : verify p = true) : Passed p := by
  obtain ⟨cal,registered,matched⟩ := calendarValid p.shape
  exact ⟨supplied ok,valid _,exactArgs _,cal,registered,matched,built _,(slots _).2.2,
    instant _,execute (bound _),present _,counted _⟩

end JsProof.Test262.IntlTemporalStyle
