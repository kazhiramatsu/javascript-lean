import ObjectIntlTemporalOverlapClock

/-!
A Date endpoint is reused twice by reference, so both conversions read
the same valueOf slot and run in the same heap. All seven options bags
are ordinary own data, with subsequent lookups of absent keys using the
standard option access schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalOverlap
open DatePrimitive (ops heap)
open DateClip (method)
open Options (ascii)

theorem repeated {ms : Int} (ok : (Dates.Epoch.finite ms).Valid)
    {slots : Slots} {owner} (hit : slots owner Service.dateTime.name = true)
    (codec : Strings.Codec) (proto : ObjectId) (parts : Bool) :
    DateClip.pair slots owner (ops ms codec) proto heap (.object 0) (.object 0) parts =
      some (.normal (ms,some ms),heap) := by
  let op := ops ms codec
  have ready : slots owner (method parts).service.name = true := by cases parts <;> exact hit
  have both : Endpoints.normalize (method parts) op proto heap (.object 0) (.object 0) =
      some (Endpoints.finish proto (.instant (.ofInt ms)) (.instant (.ofInt ms)) heap) :=
    by cases parts <;> rfl
  rw [DateClip.pair,Endpoints.run,Intl.accepts ready]
  change Outcome.after (Endpoints.normalize (method parts) op proto heap (.object 0) (.object 0)) _ = _
  rw [both,Endpoints.finish,Endpoints.Measure.bad,Dates.TimeClip.exact ok]
  change some (DateClip.result proto heap (DateClip.clipped (Dates.TimeClip.run (.ofInt ms))
    (some (Dates.TimeClip.run (.ofInt ms))))) = _
  rw [Dates.TimeClip.exact ok]
  rfl

def bag (s : Setting) : Digits.Access.Entries :=
  s.options.map fun item => (item.1,DateConflict.txt (ascii item.2))

structure Legacy : Prop where
  declared : Dates.Construct (.millis millis) (.finite millis)
  conversion : Dates.Instant.big (.ofInt millis) = some millis ∧
    Dates.Instant.decode (.finite millis) = some total
  adjustment : ∀ {zone}, ZoneFits zone →
    total / scale + zone (total / scale) = DatePrimitive.millis localTime
  access : ∀ s, DateAccess.Visited (bag s)
  bound : ∀ a b h, DateAccess.Received a b h
  single : ∀ {slots : Slots} {owner}, slots owner Service.dateTime.name = true →
    ∀ codec proto, DateClip.single slots owner (ops millis codec) proto heap (.object 0) =
      some (.normal (millis,none),heap)
  range : ∀ {slots : Slots} {owner}, slots owner Service.dateTime.name = true →
    ∀ codec proto b, DateClip.pair slots owner (ops millis codec) proto heap
      (.object 0) (.object 0) b = some (.normal (millis,some millis),heap)
  shared : ∀ p, DateCollapse.collapses p localTime localTime = true

theorem legacy : Legacy :=
  ⟨dateInput.1,converted,fun h => localized h,fun _ => DateAccess.visited _,DateAccess.received,
    fun h => DatePrimitive.single h dateInput.2,fun h => repeated dateInput.2 h,
    fun p => DateCollapse.self p _⟩

end JsProof.Objects.Intl.TemporalOverlap
