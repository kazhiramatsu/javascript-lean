import Test262IntlListRenderCompare
import Test262IntlListRenderRead

/-!
Outer transform order and per-call comparison. For each trial the conditional premise is inhabited by the stated locale pattern itself, and a varying implementation is required to agree only for the actual contexts encountered.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlListRender
open Values Objects


open Objects.Strings.Iteration (split)
open Intl.StringList (Items)

def transforms : List Objects.Value := [.object 100,.object 101,.object 102]

def verify (p : Program) :=
  !p.trials.isEmpty && p.trials.all (Trial.checked p.site p.method) &&
  wellFormed p.input && check p.site p.method (split p.input) p.final

structure Passed (p : Program) : Prop where
  lookup : Called p.site p.method
  functions : Intl.Options.Trials.Input sym transforms
  nonempty : p.trials ≠ []
  all : ∀ t ∈ p.trials, Every p.site p.method t
  text : StringInput p.input
  comparison : Compared p.site p.method (split p.input) p.final
  consistent : ∀ outer xs, Data p.site p.site.select outer xs

theorem consistent (site : Profile) (outer : Bool) (xs : Items) : Data site site.select outer xs := by
  induction xs generalizing outer with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons => exact ⟨ih false,rfl⟩

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨called _ _,Intl.Options.Trials.materialized _ _ (by decide),?_,
    fun t seen => every (ok.1.1.2 _ seen),issued ok.1.2,(compared ok.2).2,consistent _⟩
  intro missing
  rw [missing] at ok
  cases ok.1.1.1

end JsProof.Test262.IntlListRender
