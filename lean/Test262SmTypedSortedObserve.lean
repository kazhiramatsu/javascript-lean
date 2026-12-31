import Test262SmTypedSortedOrder
import Test262TypedWithLoop

/-!
Pointwise readback follows the sort, with the exact two integer interpolations of the third assertion argument. The empty row builds and sorts a genuine zero-length view and has no assertion step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSorted
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


def indexValue (down : Bool) (n i : Nat) := if down then n-i else i+1

theorem positions (down : Bool) (yes : i < n) :
    atIndex ((initial down n).map cell) i = some (cell (indexValue down n i)) ∧
    atIndex ((rising 0 n).map cell) i = some (cell (i+1)) := by
  have get := asc_index 0 yes
  rw [Nat.zero_add] at get
  exact ⟨by cases down;exact get;exact desc_index yes,get⟩

def digits (n : Nat) : Values.Text := (Nat.toDigits 10 n).map Char.toNat

theorem render (small : n < 256) : NumberText.render (.ofNat n) = some (digits n) := by
  obtain ⟨s,key,printed,_⟩ := decimal small
  have eq : digits n = s := Key.string.inj key
  rw [eq]
  exact printed

def message (i n : Nat) : Values.Text :=
  GeneratorMeta.ascii "Mismatch at index=" ++ digits i ++
    GeneratorMeta.ascii ", length=" ++ digits n

def interpolate (i n : Number) : Option Values.Text := do
  let a ← NumberText.render i
  let b ← NumberText.render n
  return GeneratorMeta.ascii "Mismatch at index=" ++ a ++ GeneratorMeta.ascii ", length=" ++ b

structure Assertion (a : Snapshot) (i n : Nat) : Prop where
  next : (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074)
  read : TypedWith.fetches a i (cell (i+1))
  context : interpolate (.ofNat i) (.ofNat n) = some (message i n)
  compared : Harness.same (cell (i+1)) (cell (i+1)) = true

def observed (w : Witness) (le : Bool) (s : History) (i n : Nat) :=
  ∀ pick, Admits pick s → Assertion ⟨w,le,DataViews.replay pick s⟩ i n

structure Row (down : Bool) (n : Nat) (le : Bool) (s t : History) : Prop where
  execution : Sorts .int32 n le grade cmp (initial down n) (rising 0 n) s t
  before : ∀ i, i < n →
    (Number.ofNat (indexValue down n i)).finiteUnits =
      some (false,(indexValue down n i)*2^1074) ∧
    ∀ pick, Admits pick s → TypedWith.fetches
      ⟨view .int32 n,le,DataViews.replay pick s⟩ i (cell (indexValue down n i))
  after : ∀ i, i < n → observed (view .int32 n) le t i n

theorem row (down : Bool) (lt : n < 256) (le : Bool) : ∃ s t, Row down n le s t := by
  obtain ⟨s,t,ok⟩ := SmTypedSeries.sorted (size down n)
    (Nat.le_trans (Nat.le_of_lt lt) (by decide)) (stored (small down lt))
    (ordered down lt) (stored (small false lt)) le
  refine ⟨s,t,ok,?_,?_⟩
  · intro i h
    have fit : indexValue down n i ≤ n := by
      unfold indexValue; split
      · exact Nat.sub_le _ _
      · exact h
    have name := (digit (Nat.lt_trans h lt)).1.canonical
    exact ⟨Number.natural_exact (Nat.le_trans fit (Nat.le_trans (Nat.le_of_lt lt) (by decide))),
      fun _ valid => ok.source.state.fetch valid (positions down h).1 name⟩
  · intro i h pick valid
    have d := Nat.lt_trans h lt
    refine ⟨Number.natural_exact (Nat.le_trans h (Nat.le_trans (Nat.le_of_lt lt) (by decide))),
      ok.returned.state.fetch valid (positions down h).2 (digit d).1.canonical,
      ?_, (Harness.same_iff ..).mpr rfl⟩
    rw [interpolate,render d,render lt]
    rfl

end JsProof.Test262.SmTypedSorted
