import Test262TypedNaNCopyBytes
import Test262TypedWindowCast
import ObjectTypedWindowBytes
import ObjectTypedWindowRefresh

/-!
The default @@species getter returns the original intrinsic. Build a
fresh destination, refresh the original length and prove a raw copy
of each octet. Direct construction ignores the helper's second argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits floats)
open TypedArraySetup (factories tracks)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedArrayStates (firstId secondId bufferId)
open TypedStaticStore (record layout)
open TypedArrays.Window (Span Invoked Copied clone)
open TypedSpecies (sourceBuffer outputBuffer resultId)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrays.Species (Produced)

def source (e : Element) : Witness :=
  ⟨0,⟨e,sourceBuffer,0,some count⟩,.live (count*e.bytes)⟩

def loaded (h : Bytes) : Bytes :=
  fun b i => if b = sourceBuffer then h bufferId i else 0

def span : Span := ⟨0,count,false⟩
def species (e : Element) := TypedSpeciesDefault.returned 2 (.size count) (fresh e count) id
def afterGetter := (TypedSpecies.call 15 (.object 2) [] TypedSpecies.initial).2

theorem size (e : Element) : (source e).length = some count := fresh_length e count

theorem constructed (e : Element) :
    Produced (species e) (source e) (.size count) TypedSpecies.initial
      (.normal (fresh e count),afterGetter) :=
  TypedSpeciesDefault.produced (src:=source e) (dst:=fresh e count) (args:=.size count)
    TypedSpecies.default ⟨⟨count,fresh_length ..,Nat.le_refl _⟩,rfl⟩ id

theorem created (e : Element) :
    Invoked (species e) (source e) span TypedSpecies.initial
      (.normal (.copy (fresh e count) (source e) 0 count),afterGetter) :=
  .normal (constructed e)
    ⟨.bytes (n:=count) (by decide : 0 < span.count) (size e),rfl⟩

structure Sliced (e : Element) (h t : Bytes) : Prop where
  copy : Copied (source e) (fresh e count) span (loaded h) t
  untouched : ∀ i, t sourceBuffer i = h bufferId i
  compared : Equal (front sourceBuffer (count*e.bytes)) (back outputBuffer (count*e.bytes))
    (count*e.bytes) t

theorem sliced (e : Element) (h : Bytes) : ∃ t, Sliced e h t := by
  let t := clone (source e) (fresh e count) span (loaded h)
  have done : Copied (source e) (fresh e count) span (loaded h) t :=
    ⟨(by decide : sourceBuffer ≠ outputBuffer),rfl,rfl⟩
  have same : ∀ i, t sourceBuffer i = h bufferId i := done.preserves
  refine ⟨t,done,same,whole ?_⟩
  intro i hit
  have equal : t outputBuffer (0+0*e.bytes+i) = loaded h sourceBuffer (0+0*e.bytes+i) :=
    done.moved.inside hit
  simp only [Nat.zero_mul,Nat.zero_add] at equal
  rw [same]
  exact equal.symm

structure Slice (e : Element) (le : Bool) : Prop where
  full : (stock e).length = some count
  method : TypedSpecies.Inherited (layout count e .passthrough) .slice
  bounds : TypedArrays.Window.Prepared (TypedWindow.ops .absent) (source e)
    ⟨.slice,.undef,.undef⟩ TypedWindow.initial (.normal span,TypedWindow.initial)
  allocation : Invoked (species e) (source e) span TypedSpecies.initial
    (.normal (.copy (fresh e count) (source e) 0 count),afterGetter)
  run : ∃ log, Built false (column count) (column count) e .passthrough le log ∧
    (∃ pick, Admits pick log) ∧ ∀ pick : Encoding, Admits pick log →
      (∀ j, j < count → (Snapshot.mk (source e) le (loaded (replay pick log))).value j =
        .primitive nan) ∧ ∃ t, Sliced e (replay pick log) t

theorem slice {e : Element} (is : Float e) (little : Bool) : Slice e little := by
  obtain ⟨log,done,legal,seen⟩ := batch is little
  refine ⟨done.size,TypedSpecies.lookup _ _,?_,created e,log,done,legal,
    fun pick allowed => ⟨seen pick allowed,sliced e _⟩⟩
  exact .convert (n:=count) (size e) (TypedArrays.Window.converted_iff.mp (by rfl))
end JsProof.Test262.TypedNaNCopy
