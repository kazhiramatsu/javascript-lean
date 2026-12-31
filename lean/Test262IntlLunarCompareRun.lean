import Test262IntlLunarCompareRead
import ObjectIntlLunarCompareCounter

/-!
Positive and split-provider routes share syntax. The alternate route
requires a derived witness, not just the assumption of a shared table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarCompare
open Values (Text Number)
open Objects


open Intl.LunarCompare

def schema (l : Bool) : Program := ⟨l,maximum l,roster l,2050,1950⟩

def verify (l : Bool) (p : Program) :=
  decide (p.lunar = l) && decide (p.bound = maximum l) &&
    decide (p.calendars = roster l) && decide (p.first = 2050) && decide (p.last = 1950)

structure Passed (l : Bool) (p : Program) : Prop where
  scope : p = schema l
  shared : ∀ run, Supplied p.lunar run → Compared p.lunar run
  regular : l = false → p.calendars.length * (p.first + 1 - p.last) * 12 * 6 = 87264
  difference : l = true → Split

theorem verified {l p} (ok : verify l p = true) : Passed l p := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨kind,bound⟩,names⟩,first⟩,last⟩ := ok
  have eq : p = schema l := by
    cases p
    dsimp only at kind bound names first last
    cases kind
    cases bound
    cases names
    cases first
    cases last
    rfl
  refine ⟨eq,allMonths _,?_,fun _ => Intl.LunarCompare.split⟩
  intro tag
  rw [eq,tag]
  change (12:Nat)*101*12*6 = 87264
  kernel_rfl

end JsProof.Test262.IntlLunarCompare
