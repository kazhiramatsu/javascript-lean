import ObjectIntlCatalogEra
import ObjectArrayEdit

/-!
The first assertion compares a literal to its zero-offset sorted
copy. The second compares values returned by supportedValuesOf to
that literal. The proposal and a conforming wider calendar roster
give distinct predictions, including the failed length check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Era
open Values (Text)
open Options (ascii)
open Locales (text)
open ArrayEdit (Request Plan relative)
open Canonical (Created normal output created)

def copy (n : Nat) : Plan := ⟨.slice,0,1,n,0,n,[]⟩
def call : ArrayEdit.Request := ⟨.slice,.object 0,[.primitive (.number .posZero)]⟩

structure SortCopy (xs : List Text) : Prop where
  start : relative xs.length (.natural 0) = 0
  count : call.count xs.length 0 (.natural 0) = xs.length
  schedule : (copy xs.length).script = (copy xs.length).copies ++ [.resize 1 xs.length]
  read : ∀ p (h : Heap Unit), Created p h xs
  clone : ∀ p (h : Heap Unit), Created p (normal p h xs).2 xs
  retained : ∀ p (h : Heap Unit),
    (normal p (normal p h xs).2 xs).2.node h.nodes.length = some (output p xs)
  sort : ArraySort.sorted keys (xs.map text) = some (xs.map text)
  unique : ∀ out, ArraySort.Ordered keys (xs.map text) out → out = xs.map text

theorem copied : SortCopy expected := by
  have bound : expected.length ≤ Arrays.maxLength := by decide
  exact ⟨rfl,rfl,ArrayEdit.slice_schedule _ rfl,fun _ _ => created _ _ bound,
    fun _ _ => created _ _ bound,fun _ h =>
      Heap.allocate_preserves (h.node_allocate _) _,sorted_unchanged outputOrder,
    fun _ => unique_result outputOrder⟩

def compare (xs ys : List Text) := decide (ys.length = xs.length) && decide (xs = ys)

structure Distinct : Prop where
  first : SortCopy expected
  firstPass : compare expected expected = true
  proposal : Available table
  current : Available extended
  proposalArray : ∀ p (h : Heap Unit), Created p h (names table)
  currentArray : ∀ p (h : Heap Unit), Created p h (names extended)
  proposalPass : compare (names table) expected = true
  mismatch : engine.length ≠ expected.length
  failed : compare (names extended) expected = false
  extras : (engine.filter fun x => !(supported x expected)) =
    [ascii "islamic",ascii "islamic-rgsa"]

theorem distinct : Distinct := by
  have yes : compare expected expected = true := by
    rw [compare,decide_eq_true rfl,decide_eq_true rfl]
    rfl
  have size : engine.length ≠ expected.length := by
    rw [lengths.2.2.2,lengths.2.1]
    decide
  refine ⟨copied,yes,draft,deployed,fun _ _ => created _ _ (by decide),
    fun _ _ => created _ _ (by decide),yes,size,?_,by kernel_rfl⟩
  change compare engine expected = false
  rw [compare,decide_eq_false (Ne.symm size)]
  rfl

end JsProof.Objects.Intl.Catalogue.Era
