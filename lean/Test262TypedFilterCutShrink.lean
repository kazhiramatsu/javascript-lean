import Test262TypedFilterCutDetach
import Test262TypedTracking
import Test262TypedArrayResizeEntry
import ObjectArrayDenseTrace

/-!
A successful unshared resize leaves a one-element tracking view live and invalidates a three-element fixed view. The remaining captured reads are missing in both modes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedWith (Image fetches)
open TypedSpecies (resultId)
open TypedTransform.Projection (Creates creates)

open DataViews (Encoding Update Admits replay)
open Resizable (Resize)

namespace Shrink

def shape : TypedTracking.Shape := ⟨3,3,1,some Case.shrink.input⟩
def layout (k : Element) (fixed : Bool) : Layout := ⟨k,0,if fixed then some 3 else none⟩
def record (k : Element) (fixed : Bool) (n : Nat) :=
  (layout k fixed).record (.live (n*k.bytes))
def snap (k : Element) (fixed le : Bool) (n : Nat) (mem : Bytes) : Snapshot :=
  ⟨record k fixed n,le,mem⟩
def build (k : Element) (fixed : Bool) : TypedArrays.Region.Input Nat :=
  {TypedTracking.init k with count:=if fixed then some (fun n => (.ok 3,n)) else none}

theorem created (k : Element) (fixed : Bool) :
    TypedArrays.Region.Constructed (build k fixed) targetId 3 (.ok (record k fixed 3),3) := by
  cases fixed
  · exact TypedTracking.created _ _
  · exact .aligned (start:=0) (t:=3) rfl (Nat.zero_mod _)
      (.supplied (conv:=fun n => (.ok 3,n)) (n:=3) (t:=3) rfl rfl
      (.success (size:=3*k.bytes) rfl (.explicit (Nat.le_of_eq (Nat.zero_add _)))))

theorem fits (k : Element) (fixed : Bool) :
    (layout k fixed).view.Fits (3*k.bytes) := by
  cases fixed
  · exact TypedTracking.fits _ _
  · exact (TypedArrays.fixed_iff (count:=3) rfl).mpr (Nat.le_of_eq (Nat.zero_add _))

theorem sized (k : Element) (fixed : Bool) : (record k fixed 3).length = some 3 := by
  cases fixed
  · exact TypedTracking.sized _ _
  · exact TypedArrays.live_length (fits k true)

theorem remaining (k : Element) (fixed : Bool) :
    (record k fixed 1).length = if fixed then none else some 1 := by
  cases fixed
  · exact TypedTracking.sized _ _
  · have short : (record k true 1).outOfBounds = true := by cases k <;> decide
    exact (TypedArrays.out_of_bounds short).1

structure Ran (k : Element) (fixed le : Bool) (h : Bytes) : Prop where
  available : (record k fixed 1).length = if fixed then none else some 1
  resize : Resize bufferId (shape.old k h) (1*k.bytes) true (true,shape.post k h)
  finished : Finished .shrink (snap k fixed le 3 h) (snap k fixed le 1 (shape.post k h).data)

theorem ran {k : Element} {fixed le : Bool} {h : Bytes}
    (origin : Image (snap k fixed le 3 h) Case.shrink.input)
    (result : Case.shrink.outcome k = true) : Ran k fixed le h := by
  let b := snap k fixed le 1 (shape.post k h).data
  have late : ∀ i, 0 < i → i < Case.shrink.count → fetches b i .undef := by
    intro i pos bound S call heap fuel
    have small : i < 10 := Nat.lt_trans bound (by decide)
    have ne : ¬ i < b.record.length.getD 0 := by
      change ¬ i < (record k fixed 1).length.getD 0
      rw [remaining]
      cases fixed
      · exact Nat.not_lt.mpr pos
      · exact Nat.not_lt.mpr (Nat.zero_le _)
    exact (TypedArrayIndex.missing (TypedSearch.key_proof small).canonical
      (TypedSpan.absent (a:=b) small ne) heap fuel).2.2 call _
  have done : Checked .shrink (snap k fixed le 3 h) b :=
    checked origin rfl ⟨rfl,rfl⟩ late
  have different : Independent b.record Case.shrink.kept.length :=
    ⟨show targetId ≠ resultId by decide,show bufferId ≠ TypedSpecies.outputBuffer by decide⟩
  exact ⟨remaining _ _,TypedTracking.extend (m:=3) (r:=1) (by decide) k 3 h,
    finished done different result⟩

structure Prepared (k : Element) (fixed le : Bool) : Prop where
  width : TypedArrayFamily.own k .constructor (.named "BYTES_PER_ELEMENT") =
    some (.data (TypedArrayBrands.number k.bytes) false false false) ∧ k.bytes ≤ 8
  creation : TypedArrays.Region.Constructed (build k fixed) targetId 3 (.ok (record k fixed 3),3)
  opens : TypedAnswer.Opens opening (layout k fixed) (3*k.bytes)
  keys : ∀ i, i < 3 → TypedSearch.KeyProof i ∧
    TypedArrayIndex.Valid (record k fixed 3) (.ofNat i) i
  start : ∃ log, Writes (record k fixed 3) le 0 Case.shrink.input Case.shrink.input [] log ∧
    Admits Update.word log ∧ ∀ pick, Admits pick log → Ran k fixed le (replay pick log)

theorem prepared {k : Element} (fixed le : Bool)
    (legal : normalize k Case.shrink.input = some Case.shrink.input)
    (result : Case.shrink.outcome k = true) : Prepared k fixed le := by
  have enc : TypedColumn.Normalized (record k fixed 3).view.element
      Case.shrink.input Case.shrink.input := TypedColumn.normalize_iff.mp legal
  obtain ⟨log,writes⟩ := enc.written (w:=record k fixed 3) le 0 []
  refine ⟨TypedArrayResize.widths _,created ..,TypedAnswer.opens _ (fits _ _),?_,
    log,writes,writes.admits,?_⟩
  · intro i inside
    have key := TypedSearch.key_proof (Nat.lt_trans inside (by decide))
    exact ⟨key,key.valid _ _ (sized ..) inside⟩
  intro pick permitted
  refine ran ⟨sized ..,TypedSpan.indexed (xs:=Case.shrink.input)
    (sized ..) (by decide) ?_⟩ result
  intro i v hit
  have read := writes.read (j:=i) (v:=v) permitted hit
  rw [Nat.zero_add] at read
  exact read

def variants := [flag false,flag true]
def outer : Heap Unit := ⟨[ArrayCallback.Dense.buffer none variants,{}],()⟩
def noCall : Calls Unit := fun _ _ _ h => (.typeError,h)
def pureValue (x : V) := decide (x = flag false ∨ x = flag true)
def Iterated := ArrayCallback.Executes (ArrayCallback.Dense.ops noCall 1 pureValue) outer
  (ArrayCallback.Dense.request 0 1) ⟨.normal .undef,outer,ArrayCallback.Dense.events 0 1 0 variants⟩

theorem iterated : Iterated :=
  ArrayCallback.Dense.executes (xs:=variants) (proto:=none) noCall 1 rfl (by decide) rfl

end Shrink
end JsProof.Test262.TypedFilterCut
