import Test262TypedCtorCopySyntax
import ObjectTypedCopy

/-!
Dense zero-filled inputs. Equal element kinds use CloneArrayBuffer.
Distinct compatible kinds perform one native decode and one native
store per element, advancing at their own byte widths.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits address)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedSpeciesDestination (zero zero_filled)
open DataViews (Bytes zeros)
open KeyedTable.Read (take word datum Reader Atom)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open TypedCtorProto.Read (small ending)

open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (lane rawCopy Copied)
open TypedArrayResize (format zeroValue codec)

def destination := targetId+1

def readAt (w : Witness) (le : Bool) (i : Nat) (h : Bytes) :=
  (format w.view.element).decode ((lane w.view le i).read h)

inductive Converted (src dst : Witness) (le : Bool) : Nat → Nat → Bytes → Bytes → Prop where
  | done : Converted src dst le i 0 h h
  | step : readAt src le i h = v →
      (format dst.view.element).encode v = some (bits,nan) →
      DataViews.Stores (lane dst.view le i) bits h next →
      Converted src dst le (i+1) count next t →
      Converted src dst le i (count+1) h t

theorem cleared (w : Witness) (le : Bool) (i : Nat) :
    readAt w le i zeros = zeroValue w.view.element := by
  rw [readAt, DataViews.Span.read,
    DataViews.pack_zero (bytes:=zeros) (fun _ => rfl), (codec _).2.1]

theorem compatible {a b : Element} (eq : big a = big b) : zeroValue a = zeroValue b := by
  have agrees (k : Element) : (format k).big = big k := by cases k <;> rfl
  rw [zeroValue,zeroValue,agrees,agrees,eq]

theorem converted (src dst : Witness) (same : big src.view.element = big dst.view.element)
    (le : Bool) (i n : Nat) : Converted src dst le i n zeros zeros := by
  induction n generalizing i with
  | zero => exact .done
  | succ n ih =>
    refine .step ((cleared src le i).trans (compatible same)) (codec _).2.2 ?_ (ih _)
    constructor
    · intro j _
      rw [DataViews.octet,Nat.zero_div]
      rfl
    · intro _ _ _
      rfl

inductive Written (w : Witness) (e : Element) (n : Nat) (le : Bool) : Bytes → Prop where
  | cloned : Path w e (.cloned n) →
      Copied w (target e n destination) 0 n n zeros h → Written w e n le h
  | converted : Path w e (.converted n) →
      Converted w (target e n destination) le 0 n zeros h → Written w e n le h

structure CopiedValues (w : Witness) (e : Element) (n : Nat) (le : Bool) (h : Bytes) : Prop where
  executed : Written w e n le h
  stable : ∀ i, h w.view.buffer i = zeros w.view.buffer i
  returned : ∀ i, i < n → readAt (target e n destination) le i h = zeroValue e

theorem copied {w : Witness} {e : Element} {n : Nat}
    (ready : Initialized e (.copy w) (geometry n))
    (apart : w.view.buffer ≠ destination+1) (le : Bool) : ∃ h, CopiedValues w e n le h := by
  rcases TypedArrays.Copy.normal.mpr ready with clone | cast
  · have bytes := TypedArrays.Copy.clone clone destination zeros
    refine ⟨_,.mk (.cloned clone bytes) (bytes.separate apart) ?_⟩
    intro i hit
    have eq := bytes.lane le hit
    rw [Nat.zero_add] at eq
    rw [readAt,eq,← bytes.same]
    exact (cleared w le i).trans (congrArg zeroValue bytes.same)
  · have eq : big w.view.element = big (target e n destination).view.element := by
      cases cast with
      | converted _ _ same => exact same
    exact ⟨zeros,.mk (.converted cast
      (converted _ _ eq _ _ _)) (fun _ => rfl) (fun i _ => cleared _ le i)⟩
end JsProof.Test262.TypedCtorCopy
