import ObjectIntlCatalogSet

/-!
Two calls with the same key allocate distinct arrays. Stable
sort preserves every string in the second array. The first array's
Set has the reported length and both reads use the same prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Canonical (normal Created output created)
open Locales (text)

abbrev Memory := Heap Unit
def nextHeap (p : ObjectId) (h : Memory) (xs : List Text) := (normal p h xs).2

structure Returned (xs : List Text) (p : ObjectId) (h : Memory) : Prop where
  first : Created p h xs
  second : Created p (nextHeap p h xs) xs
  distinct : h.nodes.length ≠ (nextHeap p h xs).nodes.length
  retained : (nextHeap p (nextHeap p h xs) xs).node h.nodes.length = some (output p xs)
  sorted : ArraySort.sorted keys (xs.map text) = some (xs.map text)
  unique : ∀ out, ArraySort.Ordered keys (xs.map text) out → out = xs.map text
  size : SizeCheck xs

theorem arrays {k xs} (book : Published k xs) (sorted : Sorted xs)
    (p : ObjectId) (h : Memory) : Returned xs p h := by
  have one := created p h book.lengths
  have node : (nextHeap p h xs).node h.nodes.length = some (output p xs) := one.node
  exact ⟨one,created p _ book.lengths,Nat.ne_of_lt (Heap.node_lt node),
    Heap.allocate_preserves node _,sorted_unchanged sorted,fun _ => unique_result sorted,
    size_check sorted⟩

end JsProof.Objects.Intl.Catalogue
