import Test262TypedWindowAliasStore
import Test262TypedSpeciesIdentityMemory

/-!
A subarray keeps the backing block and shifts each element address
by the same first index. This works for arbitrary lengths, alignment,
byte order and element widths. The second write is transported to the
source by equality of spans, without re-encoding the assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Filled region)
open TypedSetCopy (Contents)
open TypedArrays.Window (Method Request Span Bound)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedWindow (output op rebase post)
open TypedArraySetup (factories tracks)

variable {w : Witness} {x : Datum} {i first : Nat} {h t : Bytes} {le : Bool}
  {xs : Column} {cut : Span} {id : ObjectId}

theorem lane (w : Witness) (cut : Span) (id : ObjectId) (le : Bool) (i : Nat) :
    region (cut.alias w id) le i = region w le (cut.first+i) := by
  unfold region Snapshot.span Span.alias Span.view Span.offset
  dsimp only
  rw [Nat.add_mul,← Nat.add_assoc]

theorem alias_store (through : Filled (cut.alias w id) le i [x] h t) :
    Filled w le (cut.first+i) [x] h t := by
  cases through with
  | cons enc dec stored rest =>
    cases rest
    rw [lane] at stored
    exact .cons enc dec stored .nil

theorem alias_load (source : Contents w le h xs) (cut : Span) (id : ObjectId) :
    Contents (cut.alias w id) le h (xs.drop cut.first) := by
  intro i d hit
  refine Eq.trans ?_ (source _ _ (TypedSpeciesIdentity.drop_index hit))
  exact congrArg (TypedArrayResize.format w.view.element).decode
    (TypedArrays.Window.aliased cut w id le i h)

theorem reindexed (w : Witness) (le : Bool) (xs : Column)
    (same : ∀ i, h w.view.buffer i = t w.view.buffer i)
    (seen : Contents w le h xs) : Contents w le t xs := by
  intro i d hit
  refine Eq.trans ?_ (seen i d hit)
  unfold Snapshot.value
  apply congrArg
  apply DataViews.pack_congr
  intro m _
  exact (same _).symm

structure Looked (w : Witness) (le : Bool) (h : Bytes) (xs : Column) : Prop where
  size : w.length = some xs.length
  reads : TypedRange.Indexed w le h xs

def changes (xs : Column) (x y : Datum) :=
  (xs.set 1 x).set 2 y

structure Mutated (w : Witness) (cut : Span) (le : Bool) (xs : Column) (h : Bytes)
    (x y : Datum) : Prop where
  first : cut.first = 1
  same : (cut.alias w resultId).view.buffer = w.view.buffer
  effects : ∃ middle last,
    Wrote w le 1 x h middle ∧
    Looked (cut.alias w resultId) le middle ((xs.set 1 x).drop 1) ∧
    Wrote (cut.alias w resultId) le 1 y middle last ∧
    Looked w le last (changes xs x y)

theorem mutations (first : cut.first = 1) (size : w.length = some xs.length)
    (view : (cut.alias w resultId).length = some (xs.length - 1))
    (length : 2 < xs.length ∧ xs.length ≤ 10) (before : Contents w le h xs)
    (xOK : allowed w.view.element x = true) (yOK : allowed w.view.element y = true) :
    Mutated w cut le xs h x y := by
  have lo : 1 < xs.length := Nat.lt_trans (by decide) length.1
  have right : 1 < xs.length - 1 := Nat.lt_sub_of_add_lt length.1
  obtain ⟨middle,sampleSet,edited⟩ := write xOK size lo (by decide) le h
  have current := updated before lo edited
  have seen := alias_load current cut resultId
  rw [first] at seen
  have count : ((xs.set 1 x).drop 1).length = xs.length - 1 := by
    rw [List.length_drop,List.length_set]
  have small : ((xs.set 1 x).drop 1).length ≤ 10 := by
    rw [count]
    exact Nat.le_trans (Nat.sub_le _ _) length.2
  have width := view.trans (congrArg some count.symm)
  obtain ⟨last,aliasSet,final⟩ := write (w:=cut.alias w resultId) yOK view right
    (by decide) le middle
  have second := alias_store final
  rw [first] at second
  have fit : 2 < (xs.set 1 x).length := by rw [List.length_set];exact length.1
  have endState : Contents w le last (changes xs x y) := updated current fit second
  have equal : (changes xs x y).length = xs.length := by
    rw [changes,List.length_set,List.length_set]
  have sz := size.trans (congrArg some equal.symm)
  exact ⟨first,rfl,middle,last,sampleSet,⟨width,TypedRange.indexed width small seen⟩,
    aliasSet,⟨sz,TypedRange.indexed sz (Nat.le_trans (Nat.le_of_eq equal) length.2) endState⟩⟩
end JsProof.Test262.TypedWindowAlias
