import Test262TypedInPlaceSurfaceExtra

/-!
Retain the ordinary projection through each actual indexed operation.
Only fresh own keys are read back. Byte order and factory order remain parameters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)
open TypedArrayIndex (Classified fetch)
open TypedArrayOrdinary (allowed allowed_iff)
open TypedCtorNew (Source Made)
open TypedColumn (ready built witness input normalize)

namespace Ordinary
open TypedArrayOrdinary (State call)
def hook : TypedArrayWrite.Primitive State := fun _ _ => none

def readAt (w : Witness) (le : Bool) (s : History) (h : Memory) (j : Nat) (x : Datum) :=
  fetch call ⟨w,le,DataViews.replay Update.word s⟩ h (Assign.indexKey j) (.object w.id) 4 =
    some (.normal (.primitive x),h)

def setAt (w : Witness) (le : Bool) (s : History) (h : Memory) (j : Nat) (x : Datum) (t : History) :=
  TypedArrayWrite.setIndexed hook call ⟨w.id,w.view,le⟩ ⟨w.capacity,replay Update.word s,h⟩
    (Assign.indexKey j) (.primitive x) (.object w.id) =
    some (.normal true,⟨w.capacity,replay Update.word t,h⟩)

inductive Kept (w : Witness) (le : Bool) (n : Nat) (h : Memory) :
    Nat → History → History → Prop where
  | empty : Kept w le n h (n/2) s s
  | more : i < n/2 → readAt w le s h i x → readAt w le s h (upper n i) y →
      setAt w le s h i y r → setAt w le r h (upper n i) x t →
      Kept w le n h (i+1) t last → Kept w le n h i s last

theorem preserved {w : Witness} {le : Bool} {n i : Nat} {s t : History}
    (ok : Steps w le n i s t) (h : Memory) (valid : ∀ u ∈ s, u.Valid) :
    Kept w le n h i s t := by
  induction ok with
  | done => exact .empty
  | more turn pair _ ih =>
    obtain ⟨_,_,x,y,r,left,right,putL,one,putR,two⟩ := pair
    have canonical := DataViews.canonical valid
    exact .more turn (left _ canonical State call h 4) (right _ canonical State call h 4)
      (putL State hook call h) (putR State hook call h) (ih (two.valid (one.valid valid)))

end Ordinary

def source (n : Nat) : Source := .count n
def record (n : Nat) (e : Element) (f : Factory) := ((source n).sample e).record e f
def focused (n : Nat) (e : Element) (f : Factory) := {record n e f with id:=0}

structure Returned (n : Nat) (v : Fields) (i : SymbolId) (e : Element) (f : Factory) (le : Bool) :
    Prop where
  project : focused n e f = {record n e f with id:=0}
  made : Made (source n) e f le DataViews.zeros
  opened : TypedReverse.Opened (focused n e f)
  fields : Ordinary.Added v i
  reversal : let w := focused n e f
    let h := Ordinary.output v i
    ∃ t, Complete w le n n (fun _ => TypedSwaps.zero e) [] t (.object 0) ∧
      Ordinary.Kept w le n h 0 [] t ∧ Blank t ∧
      ∀ pick, Admits pick t → Ordinary.Projected ⟨w,le,replay pick t⟩ v i

theorem roster (f : Features) :
    TypedArraySetup.factories .mutable f = ({f with immutable:=false}).factories := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> rfl

theorem returned {n : Nat} {e : Element} {f : Factory} {flags : Features}
    (small : n ≤ 64) (ready : (source n).valid e = true)
    (selected : f ∈ TypedArraySetup.factories .mutable flags)
    (v : Fields) (i : SymbolId) (le : Bool) : Returned n v i e f le := by
  have legal := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).1
  have enough := TypedArraySetup.in_bounds legal f
  have len : (focused n e f).length = some n :=
    (TypedArrayIndex.length legal f).trans (congrArg some ((source n).length e))
  have chosen : f ∈ ((source n).sample e).options {flags with immutable:=false} := by
    rw [roster] at selected
    rw [TypedCtorNew.options_match _ _ _ (fun _ => rfl)]
    exact selected
  have physical : Made (source n) e f le DataViews.zeros := by
    refine ⟨True.intro,⟨TypedArraySetup.built legal (TypedArrayIndex.chosen chosen),
      TypedArrayIndex.length legal f,?_,fun h => (by cases h),fun h => (by cases h)⟩,
      TypedCtorNew.projected _ _ rfl⟩
    exact TypedSpeciesDestination.zero_filled _ _ _ n
  have names : TypedSwaps.Named n :=
    fun _ inside => TypedIndices.bounded (Nat.lt_of_lt_of_le inside small)
  obtain ⟨t,run⟩ := TypedSwaps.execute (Nat.le_refl _) len names
    (TypedSwaps.blank.cells (focused n e f) le n)
  exact ⟨rfl,physical,TypedReverse.opened rfl enough,Ordinary.added v i,t,run,
    Ordinary.preserved run.run _ TypedSwaps.blank.valid,run.run.blank len TypedSwaps.blank,
    fun _ _ => Ordinary.projected rfl v i⟩
end JsProof.Test262.TypedInPlaceSurface
