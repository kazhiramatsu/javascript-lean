import Test262IntlTemporalEraValues
import ObjectIntlSubsecondPair
import ObjectIntlDateCollapse

/-!
Date.prototype.toLocaleString and DateTimeFormat.prototype.formatRange have
different defaults. The Date range ends at 1 ms and the Temporal range
ends at 1 second. Require the host range-pattern stop for date-only
collapse, and keep the common Gregorian date block a separate premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalEra
open Values (Text Number)
open Objects


open Intl.TemporalEra
open Intl.Options (ascii)
open Temporal (World Family Payload)
open TemporalConstruct (Literal Input)


open Intl.DateCollapse (Policy gap collapses)
open Dates (Parts Epoch)

def epoch (ms : Int) : Parts := {year:=1970,month:=0,ms}
def loc (f : Option Intl.DatePlain.Request → Int → Text) :=
  f (Intl.DatePlain.get .dateTime true request) 0

theorem madeZero : Dates.Construct (.millis 0) (.finite 0) ∧ (Epoch.finite 0).Valid :=
  Dates.construct rfl

theorem madeOne : Dates.Construct (.millis 1) (.finite 1) ∧ (Epoch.finite 1).Valid :=
  Dates.construct rfl

theorem zeroSame (f : Option Intl.DatePlain.Request → Int → Text) :
    f (solve .instant) (0 / 1000000) = loc f := by
  rw [loc,localeString];rfl

theorem cancels (r : Policy) (digits : r.digits = none) :
    collapses r (epoch 0) (epoch 1) = true ↔ gap r = true := by
  rw [Intl.DateCollapse.default_criterion (a:=epoch 0) (b:=epoch 1) rfl r digits]
  exact ⟨fun h => h.elim id (fun bad => by cases bad),Or.inl⟩

structure EpochPair (m : Form) : Prop where
  startDate : Dates.Construct (.millis 0) (.finite 0)
  endDate : Dates.Construct (.millis 1) (.finite 1)
  times : Intl.DatePrimitive.millis (epoch 0) = 0 ∧ Intl.DatePrimitive.millis (epoch 1) = 1
  convert : ∀ {slots : Intl.Slots} {owner}, slots owner Intl.Service.dateTime.name = true →
    ∀ codec proto,
      Intl.DateClip.pair slots owner (Intl.Subsecond.ops 0 1 codec) proto
        Intl.Subsecond.heap (.object 0) (.object 4) false =
      some (.normal (0,some 1),Intl.Subsecond.heap)
  dateFields : Intl.DatePlain.get .date true request =
    some ⟨[.year,.month,.day,.era],none⟩
  collapse : ∀ r : Policy, r.digits = none →
    (collapses r (epoch 0) (epoch 1) = true ↔ gap r = true)
  instantStart : sample m .instant false = .instant 0
  instantEnd : sample m .instant true = .instant 1000000000
  distinctEnds : (1000000000 : Int) / 1000000 = 1000 ∧ (1000 : Int) ≠ 1

theorem epochPair (m) : EpochPair m :=
  ⟨madeZero.1,madeOne.1,⟨rfl,rfl⟩,fun hit codec proto =>
    Intl.Subsecond.pair madeZero.2 madeOne.2 hit codec proto false,dateOnly,cancels,
    rfl,rfl,⟨rfl,by decide⟩⟩

end JsProof.Test262.IntlTemporalEra
