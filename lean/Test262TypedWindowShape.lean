import Test262TypedWindowCast

/-!
Native species construction with an exact byte region or a new block.
Results use a scoped fresh object ID in each independent comparison.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)


def op : Method → TypedSpecies.Op
  | .slice => .slice
  | .subarray => .subarray

def output (w : Witness) (cut : Span) : Method → Witness
  | .slice => fresh w.view.element cut.count
  | .subarray => cut.alias w resultId

/-- The native constructors receive a length argument for a new backing
allocation and a two- or three-argument region for a sharing result. -/
inductive Native (w : Witness) : Arguments → Witness → Prop where
  | create : Native w (.size n) (fresh w.view.element n)
  | view {cut : Span} {n : Nat} : Bound cut n →
      w.capacity = .live (w.view.offset+n*w.view.element.bytes) →
      Native w (.region w.view.buffer (cut.offset w.view) cut.fixed) (cut.alias w resultId)

structure Constructed (w : Witness) (cut : Span) (m : Method) : Prop where
  native : Native w (cut.arguments w.view m) (output w cut m)
  length : (output w cut m).length = some cut.count
  different : (output w cut m).id ≠ w.id
  created : Produced (returned 2 (cut.arguments w.view m) (output w cut m) id)
    w (cut.arguments w.view m) TypedSpecies.initial
    (.normal (output w cut m),(TypedSpecies.call 15 (.object 2) [] TypedSpecies.initial).2)

variable {a : Input} {e : Element} {f : Factory} {cut : Span}

theorem extent (a : Input) (e : Element) (f : Factory) :
    (original a e f).capacity =
      .live ((original a e f).view.offset+a.cells.length*(original a e f).view.element.bytes) := by
  change TypedArrays.Capacity.live (a.cells.length*e.bytes) = .live (0+a.cells.length*e.bytes)
  rw [Nat.zero_add]

theorem constructed (ok : Bound cut a.cells.length) (e : Element) (f : Factory) (m : Method) :
    Constructed (original a e f) cut m := by
  have size : (output (original a e f) cut m).length = some cut.count := by
    cases m with
    | slice => exact TypedSpeciesDefault.fresh_length _ _
    | subarray => exact ok.alias_length (extent a e f)
  refine ⟨?_,size,?_,produced TypedSpecies.default ?_ id⟩
  · cases m with
    | slice => exact .create
    | subarray => exact .view ok (extent a e f)
  · cases m <;> exact (by decide : (10:Nat) ≠ 0)
  · refine ⟨⟨_,size,?_⟩,?_⟩
    · cases m with
      | slice => exact Nat.le_refl _
      | subarray => exact Nat.zero_le _
    · cases m <;> rfl
end JsProof.Test262.TypedWindow
