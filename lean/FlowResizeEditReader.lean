import FlowResizeIterationStart
import FlowTypedResizeView
import FlowTypedSetStoreHistory
import Test262IteratorResizeEditCompare

/-! Execute the byte-length calculation, create a full fixed view,
borrow its value iterator and track the physical cursor all the way
through the final result object. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeEdit
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory base ops)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
open IteratorResize (iterator)
open IteratorResizeEdit (fixed plan numbers Gathered)
open Objects.DataViews (zeros)
open Compound.BinaryArithmetic (quotient)
open TypedResizeComposition (openView open_iff)
open ResizeIteration (Borrow borrow_iff Physical physical_iff)
open Values (Datum Number)
variable {xs : List Datum}

def divide (e : Element) : Code Block Number :=
  .read fun b => Flow.Linear.fetch (quotient (.ofNat b.size) (.ofNat e.bytes)) fun q => .done q

theorem divide_iff :
    Trace (divide e) b (.ofNat s.size) b ↔
      quotient (.ofNat b.size) (.ofNat e.bytes) = some (.ofNat s.size) := by
  rw [Trace,Flow.VM.execution_iff,divide,Runs.read_iff,Flow.Linear.fetch_runs]
  constructor
  · rintro ⟨q,eq,run⟩
    obtain ⟨rfl,_⟩ := Runs.done_iff.mp run
    exact eq
  · exact fun ok => ⟨_,ok,.done⟩

def allocate (s : Buffer) (e : Element) :=
  let h := extent e s.size zeros
  TypedSetStoreComposition.assertResult (openView owner ((fixed s.size).view e) h)
    ((fixed s.size).record e h)

theorem allocated_iff : Trace (allocate s e) () () () ↔
    ((fixed s.size).view e).offset % e.bytes = 0 ∧
      ((fixed s.size).view e).Fits (s.size*e.bytes) := by
  rw [allocate]
  dsimp only
  rw [TypedSetStoreComposition.assert_iff,open_iff,Objects.Resizable.create_iff]
  exact ⟨fun ready => ⟨ready.aligned,ready.fits⟩,fun h => ⟨h.1,h.2,rfl⟩⟩

def Reading (e : Element) (le : Bool) (s : Buffer) (b : Block) (xs : List Datum) :=
  Trace (divide e) b (.ofNat s.size) b ∧ Trace (allocate s e) () () () ∧ Borrow .value ∧
  ∃ final after, Physical e le (plan s.size) {memory:=s} b
    (iterator .value).active (.complete,final) after ∧ numbers final.rev.reverse = some xs

theorem reading_iff : Reading e le s b xs ↔ Gathered e le s b xs := by
  rw [Reading,divide_iff,allocated_iff,borrow_iff]
  constructor
  · rintro ⟨n,ready,call,final,after,tr,ok⟩
    exact ⟨n,ready,call,_,_,physical_iff.mp tr,ok⟩
  · rintro ⟨n,ready,call,final,after,tr,ok⟩
    exact ⟨n,ready,call,_,_,physical_iff.mpr tr,ok⟩

end JsProof.Test262.ResizeEdit
