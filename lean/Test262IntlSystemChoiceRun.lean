import Test262IntlSystemChoiceRead

/-!
Check the literals in each branch independently of the locale table.
Every reachable branch performs its own option resolution and readback.
The host trace separately requires non-vacuous observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSystemChoice
open Values Objects


open Objects.Intl.SystemChoice
open Objects.Intl.CollatorRequested (Base)
open Objects.Intl.Numeral (Catalog)

def agrees (x : Guarded) (k : Intl.SystemChoice.Kind) :=
  decide (x.guardValue = k.name) && decide (x.suffix = k.suffix) && decide (x.expected = k.name)

def verify (usesIncludes : Bool) : Program → Bool
  | .casing a b => usesIncludes && agrees a .latin && agrees b .arabic
  | .options => !usesIncludes

structure Reached (r : Guarded) (k : Intl.SystemChoice.Kind) : Prop where
  tested : r.guardValue = k.name
  actual : r.suffix = k.suffix
  selected : ∀ b d, Casing b d k ∧
    (includes d k = true →
      Intl.Language.parts (b.tag ++ r.suffix) = pieces b k ∧ Trial b d (some k.name) none r.expected)

theorem reached {r k} (ok : agrees r k = true) : Reached r k := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.1.2,fun b d => ⟨casing b d k,?_⟩⟩
  rw [ok.1.2,ok.2]
  exact (casing b d k).inside

structure Passed (usesIncludes : Bool) (p : Program) : Prop where
  selection : ∀ b d, Discovery b d
  tested : match p with
    | .casing x y => usesIncludes = true ∧ Reached x .latin ∧ Reached y .arabic
    | .options => usesIncludes = false ∧ ∀ b d, Matrix b d

theorem verified {usesIncludes p} (ok : verify usesIncludes p = true) : Passed usesIncludes p := by
  refine ⟨discoveryProof,?_⟩
  cases p with
  | casing x y =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨ok.1.1,reached ok.1.2,reached ok.2⟩
  | options =>
    rw [verify,Bool.not_eq_true'] at ok
    exact ⟨ok,Objects.Intl.SystemChoice.matrix⟩

end JsProof.Test262.IntlSystemChoice
