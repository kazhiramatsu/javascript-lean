import ObjectIntlDateFraction
import ObjectIntlDateFractionMap
import ObjectIntlDateFractionZip

/-!
All locale and pattern choices are abstracted by a single stable partition for each normalized window of the same DateTimeFormat instance. No language, field spelling or concrete clock time is selected. Preserve range annotations in the zip case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateFraction
open Values (Text)
open DateClip (Window)
open DatePlain (render Entry)

structure Catalog where
  rows : Window → List Row
  count : ∀ w, (rows w).length ≤ Arrays.maxLength
  fits : ∀ w, (render ((rows w).map Row.part)).length ≤ 9007199254740991

def Catalog.pattern (c : Catalog) : DateClip.Pattern where
  entries w := (c.rows w).map Row.part
  room w := by rw [List.length_map];exact c.count w

def Mapped (xs : List Row) := ∀ (call : Calls Unit) fn,
  ∃ t o, Combined (xs.map Row.part) call fn t o

inductive Same : Bool → Bool → List Row → List Row → Prop where
  | strings : render (xs.map Row.part) = render (ys.map Row.part) → Same r false xs ys
  | joined : Mapped xs → Mapped ys → render (xs.map Row.part) = render (ys.map Row.part) →
      Same false true xs ys
  | compared : Zipped xs true → Same true true xs xs

theorem stable (c : Catalog) (range parts : Bool) {w z} (same : w = z) :
    DateClip.format c.pattern parts w = DateClip.format c.pattern parts z ∧
    Same range parts (c.rows w) (c.rows z) := by
  subst z
  refine ⟨rfl,?_⟩
  cases parts with
  | false => exact .strings rfl
  | true =>
    cases range with
    | false =>
      have run : Mapped (c.rows w) := fun call fn =>
        combine (c.pattern.room w) (c.fits w) call fn
      exact .joined run run rfl
    | true => exact .compared (zipped (c.count w) true)

end JsProof.Objects.Intl.DateFraction
