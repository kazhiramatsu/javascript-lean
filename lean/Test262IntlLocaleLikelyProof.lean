import Test262IntlLocaleLikelyEntries
import Test262IntlLocaleLikelyExpanded
import ObjectIntlLocaleLikelyHeap

/-!
A base check covers every source iteration including the outer idempotence
assertion. The nested loop reattaches one of the canonical suffixes only
after selecting likely subtags. No supported locale can be skipped here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLikely
open Values Objects


open Intl.LocaleLikely

theorem member {op tails} {ps : List Pair} {v : Check × String} (hit : v ∈ ps.flatMap (repetitions op tails)) :
    Prod.fst v ∈ ps.flatMap (Pair.checks op) := by
  induction ps with
  | nil => cases hit
  | cons p ps ih =>
    change v ∈ repetitions _ _ p ++ ps.flatMap _ at hit
    rw [List.mem_append] at hit
    change v.1 ∈ Pair.checks _ p ++ ps.flatMap _
    rw [List.mem_append]
    rcases hit with row | tail
    · apply Or.inl
      rw [repetitions,List.mem_cons] at row
      rcases row with rfl|row
      · exact .head _
      · clear ih
        induction tails with
        | nil => cases row
        | cons s tails ih' =>
          cases row with
          | head => exact .tail _ (.head _)
          | tail _ tail => exact ih' tail
    · exact .inr (ih tail)

theorem direct {v : Check × String} {cs : List Check} (hit : v ∈ cs.map fun c => (c,"")) :
    v.1 ∈ cs := by
  induction cs with
  | nil => cases hit
  | cons c cs ih =>
    cases hit with
    | head => exact .head _
    | tail _ h => exact .tail _ (ih h)

theorem base {p v} (hit : v ∈ comparisons p) : Prod.fst v ∈ basis p := by
  cases p with
  | convert => exact direct hit
  | remove => exact member hit
  | likely =>
    rw [comparisons,List.mem_append] at hit
    rw [basis,List.mem_append]
    exact hit.imp member member

def Uses (p : Program) (d : Table) :=
  ∀ c ∈ basis p, Agrees d c.before.canonical.base

structure Passed (p : Program) : Prop where
  dictionaries : ∀ ps ∈ IntlLocaleLikely.dictionaries p, Enumerated ps
  populated : Uses p sample
  checks : ∀ c ∈ basis p, Proven c
  expanded : ∀ v ∈ comparisons p, Expanded v
  runs : ∀ d, Uses p d → ∀ v ∈ comparisons p,
    observed d v.1 v.2 = v.1.expected ++ v.2
  calls : ∀ d, Uses p d → ∀ v ∈ comparisons p, Called d v.1 v.2
  final : p = .likely → Intl.LocaleEntry.RangeFailure privateOnly

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,checked_all] at ok
  refine ⟨enumerated p,fun _ _ => consistent _,fun _ hit => prove (ok.1 _ hit),fun _ hit => expand hit,?_,?_,?_⟩
  · intro d matchKeys v hit
    exact (prove (ok.1 _ (base hit))).answer d (matchKeys _ (base hit)) _
  · intro d matchKeys v hit
    exact called (prove (ok.1 _ (base hit))) (matchKeys _ (base hit)) _
  · intro eq
    have check := ok.2
    rw [eq] at check
    exact Intl.LocaleEntry.rejected check

end JsProof.Test262.IntlLocaleLikely
