import ObjectIntlZoneClockTime
import ObjectIntlCatalogOffsets

/-!
The sign of an Etc/GMT name is opposite to an ISO offset sign. Treat
the IANA offset table as explicit data, and prove equality for every
short pattern depending only on the adjusted local time.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneClock
open Values (Text)
open Catalogue.Table (TimeZones zone)

def named (east : Bool) (i : Nat) := if east then Int.ofNat i * 60 else -(Int.ofNat i * 60)
def limit (east : Bool) := if east then 14 else 12

structure Registry (xs : List Text) extends TimeZones xs where
  minutes : Text → Int → Int
  rule : ∀ east i, 0 < i → i ≤ limit east → ∀ ms, minutes (zone east i) ms = named east i

def matchesZone (name : Text) (n : Int) : Bool :=
  let east := decide (0 < n)
  let i := n.natAbs / 60
  decide (0 < i) && decide (i ≤ limit east) && decide (name = zone east i) &&
    decide (n = named east i)

structure Equal (name : Text) (n ms : Int) : Prop where
  reverses : ∃ east i, 0 < i ∧ i ≤ limit east ∧ name = zone east i ∧ n = named east i ∧
    (∀ (render : Int → Text), render (shifted ms n) = render (shifted ms (named east i)))
  normal : ∀ {xs} (r : Registry xs), Catalogue.lookup name r.records = some name ∧
    r.minutes name ms = n ∧
    ∀ (render : Int → Text), render (shifted ms n) = render (shifted ms (r.minutes name ms))

theorem equal {name n} (ok : matchesZone name n = true) (ms : Int) : Equal name n ms := by
  let east := decide (0 < n)
  let i := n.natAbs / 60
  change (decide (0 < i) && decide (i ≤ limit east) && decide (name = zone east i) &&
    decide (n = named east i)) = true at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨low,high⟩,spelling⟩,right⟩ := ok
  refine ⟨⟨east,i,low,high,spelling,right,fun render =>
    congrArg (fun d => render (shifted ms d)) right⟩,?_⟩
  intro xs r
  have found := r.primaryNames _ (r.fixed east i low high) rfl
  rw [← spelling] at found
  have shift : r.minutes name ms = n := by rw [spelling,r.rule east i low high ms,← right]
  refine ⟨Catalogue.primary r.toTimeZones.toZones found,shift,?_⟩
  intro render
  rw [shift]

end JsProof.Objects.Intl.ZoneClock
