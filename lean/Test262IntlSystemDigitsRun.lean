import Test262IntlSystemDigitsRead
import ObjectIntlSystemDigitsModel

/-!
Quantify over heap, service choices and locale data. The helper object and
the positive decimal pattern are host preconditions checked before replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSystemDigits
open Values Objects


open Objects.Intl
open Objects.Intl.SystemDigits

def verify (p : Program) : Bool :=
  decide (p.width = 10 ∧ p.start = 0 ∧ p.stop = 9)

structure Passed (p : Program) : Prop where
  width : p.width = 10
  initial : p.start = 0
  inclusive : p.stop = 9
  checks : table.length * (1 + indices.length) = 858
  numeric : ∀ r ∈ table, r.alphabet.values.length = p.width ∧
    ∀ i ∈ indices, Step r.alphabet i ∧ expected r.alphabet i = some (SystemDigits.digit r.alphabet i)
  concrete : ∃ t j ids, EntryPairs.Visit heap t 3 (table.map row) j ids ∧ Series language heap t table ids
  ordinary : ∀ {xs} (locale : Locale xs), locale.Plain →
    ∀ {h : Bound.State} {i}, EntryPairs.Origin h i (table.map row) →
    ∃ t j ids, EntryPairs.Visit h t i (table.map row) j ids ∧ Series locale h t table ids

theorem verified {p} (ok : verify p = true) : Passed p := by
  obtain ⟨size,first,last⟩ := of_decide_eq_true ok
  exact ⟨size,first,last,rfl,fun r mem => ⟨(units _).trans size.symm,
    fun i hit => ⟨step _ i hit,same (checked mem) hit⟩⟩,entries ordinary origin,fun {_} _ plain {_ _} origin => entries plain origin⟩

end JsProof.Test262.IntlSystemDigits
