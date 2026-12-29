import Test262TypedStaticEditStore

/-!
Each written sameValue check observes a numeric own property. The
descriptor is derived from the current snapshot and each key has a
canonical numeral classification. The caller checks length separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedStaticEdit
open Objects Values
open TypedArrayWrite (Layout)
open TypedArrays.Species (number)
open Assign (indexKey)

def cells (a : Image) (c : Layout) : Nat → List Nat → Bool
  | _,[] => true
  | i,x::xs =>
    decide (i < 10 ∧ (a.snap c).descriptor (.ofNat i) =
      some (Descriptor.fresh (number x))) && cells a c (i+1) xs

inductive Seen (a : Image) (c : Layout) : Nat → List Nat → Prop
  | nil : Seen a c i []
  | step : (∀ (S : Type) (h : Heap S) fn fuel,
      TypedArrayIndex.fetch fn (a.snap c) h (indexKey i) (.object c.id) fuel =
        some (.normal (number x),h)) →
      Seen a c (i+1) xs → Seen a c i (x::xs)

theorem seen {a c i xs} (ok : cells a c i xs = true) : Seen a c i xs := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨test,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨small,desc⟩ := of_decide_eq_true test
    refine .step ?_ (ih next)
    intro S h fn fuel
    have found := TypedArrayIndex.Lookup.numeric (a:=a.snap c)
      (h:=h) (fuel:=fuel) (TypedSearch.key_proof small).canonical
    rw [desc] at found
    exact TypedArrayIndex.fetch_iff.mpr ⟨_,found,.data⟩

end JsProof.Test262.TypedStaticEdit
