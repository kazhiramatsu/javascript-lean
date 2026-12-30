import ObjectIntlLanguageIdParts
import Test262IntlDatePlainRead
import Test262IntlDatePlainValues
import Test262IntlDatePlainPattern

/-!
Certification checks the locale, every style and every input. Gregorian partial dates require an exact calendar match. ISO dates and times use the ordinary plain-input rules. Each of the six calls is bound to the same initialized inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDatePlain
open Values (Text)
open Objects


open Intl.DatePlain (styles)
open Intl.Options (ascii)
open TemporalConstruct (Literal)

def slot (parts : Bool) (p : Program) := decide (p.reference.isNone = parts)
def verify (parts : Bool) (p : Program) :=
  slot parts p && localeOk p.locale && decide (p.order = styles) && (sources p).isSome

def Admitted (s : CalendarShape) (args : List Literal) (env : Host) (locale : Text) :=
  partialDate s = true →
    ∃ id, TemporalConstruct.atIndex args 2 = some (.text id) ∧
      env.calendars.has id = true ∧ env.selected locale = id

theorem matched {s args n} (a : Operand s args n) {data p q}
    (good : LocaleData data p q) : Admitted s args data p.locale :=
  fun valid => ⟨gregory,a.calendar valid,good.available,good.matching⟩

structure Performed (data : Host) (p : Program) (q : Schedule) : Prop where
  left : Admitted p.shape p.left data p.locale
  right : ∀ xs, p.right = some xs → Admitted p.shape xs data p.locale
  iterations : ∀ style ∈ p.order, IterationResult data p q style

structure Passed (parts : Bool) (p : Program) : Prop where
  form : p.reference.isNone = parts
  locale : Intl.LanguageId.Grammar (Intl.LanguageId.parse p.locale) ∧
    (Intl.LanguageId.parse p.locale).render = p.locale
  order : p.order = styles
  traversal : Visited p.order
  result : ∃ q, sources p = some q ∧ Materialized p q ∧ Ready p.shape q ∧
    ∀ data, LocaleData data p q → Performed data p q

theorem verified {parts p} (ok : verify parts p = true) : Passed parts p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,slot,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨shape,locale⟩,order⟩,ready⟩ := ok
  refine ⟨shape,?_,order,order.symm ▸ visits,?_⟩
  · rw [localeOk,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at locale
    rcases locale with name|name <;> rw [name] <;> exact ⟨Intl.LanguageId.grammar rfl,rfl⟩
  · cases hs : sources p with
    | none => rw [hs] at ready;cases ready
    | some q =>
      have pair := inputs hs
      refine ⟨q,rfl,pair,constructed pair,?_⟩
      intro data env
      refine ⟨matched pair.1 env,?_,?_⟩
      · intro xs defined
        have b := pair.2.1
        unfold Right at b
        rw [defined] at b
        cases h : q.right <;> rw [h] at b
        · exact False.elim b
        exact matched b env
      · intro style hit
        exact perStyle env hit (order ▸ hit)

end JsProof.Test262.IntlDatePlain
