import Test262IntlFirstDayPaths
import ObjectIntlDigitPair
import Test262IntlLanguageTagsSite

/-!
Bind a finite array of passive, distinct row handles to the two
position iterator proof for each row. The projections preserve
primitive values and the observed iteration order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFirstDay
open Values Objects


open IntlLanguageTags (Entered locale)
open Intl.Digits.Pair (Bound bound)
open Intl.Options.Trials (materialized)
open Intl.Weekday (options)

def iterator := Symbols.Constant.iterator.id
def handles (ts : List Trial) := (List.range ts.length).map fun i => Objects.Value.object (300+i)

def verify (p : Program) :=
  !p.trials.isEmpty && decide (p.trials.length ≤ 64) && p.trials.all (accepted p.form)

structure Passed (p : Program) : Prop where
  ctor : Entered .locale
  table : Intl.Options.Trials.Input iterator (handles p.trials)
  populated : p.trials.isEmpty = false
  rows : ∀ x ∈ p.trials, Bound iterator (.primitive x.source.datum) (.primitive x.result.datum) ∧
    Paths p.form x

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    Values.checked_all] at ok
  refine ⟨locale,materialized _ _ ?_,ok.1.1,fun t hit => ⟨bound ..,paths (ok.2 _ hit)⟩⟩
  rw [handles,List.length_map,List.length_range]
  exact Nat.le_trans ok.1.2 (by decide)

end JsProof.Test262.IntlFirstDay
