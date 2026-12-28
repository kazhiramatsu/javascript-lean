import Test262TypedSetContentRead

/-!
One-element set between fresh buffers from the fitted typed path.
A content-type mismatch precedes CopyDataBlockBytes and all element
conversions. It preserves the whole backing memory. Success retains
the input block and reads the asserted cell from the current target.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetContent
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetTables (Initialized transferred Transferred)
open TypedArrays.Transfer (offset_normal target_live typed_source mismatch)

variable {a b : Witness} {e d : Element} {f g : Factory} {n : Nat}

theorem mismatch_unchanged (pair : Pair a b n n) (different : big a.view.element ≠ big b.view.element)
    (h : Heap Bytes) :
    Runs (remote a b .undef) (rawOps (TypedSetCopy.slots a b) (TypedSetCopy.load a b)) h .start
      ⟨.kind,.typeError,h⟩ := by
  refine offset_normal (t:=h) (d:=.nan) pair.target.object rfl ?_
  exact .next (target_live pair.target.inspect)
    (.next (typed_source pair.source.object pair.source.inspect)
      (mismatch (Nat.le_refl _) different))

def zero (k : Family) : Datum := if k = .big then .big 0 else .number (.ofNat 0)

def Program.test (p : Program) (e d : Element) :=
  exactCell e p.value && exactCell d (zero p.mode.target) &&
  if p.mode = .between then decide (big e = big d) && exactCell d p.value
  else decide (big e ≠ big d)

def verify (p : Program) :=
  TypedSetTables.Supply.support .factory .mutable [p.value] &&
  (p.mode.source.elements true).all (fun e => (p.mode.target.elements true).all (p.test e))

def checkCell (b : Witness) (le : Bool) (last : Bytes) (x : Datum) :=
  ∀ (call : Calls Unit) (h : Heap Unit) (fuel : Nat),
    TypedArrayIndex.fetch call ⟨b,le,last⟩ h (Assign.indexKey 0) (.object b.id) fuel =
      some (.normal (.primitive x),h)

inductive Observed (value : Datum) (k : Family) (a b : Witness)
    (le : Bool) (before : Bytes) : Mode → Prop where
  | returned : Transferred a b le .undef 0 [zero k] [value] before last →
      (∀ j, last a.view.buffer j = before a.view.buffer j) →
      checkCell b le last value → Observed value k a b le before .between
  | threw : mode ≠ .between →
      Runs (remote a b .undef) (rawOps (TypedSetCopy.slots a b) (TypedSetCopy.load a b))
        ⟨[],before⟩ .start ⟨.kind,.typeError,⟨[],before⟩⟩ →
      Observed value k a b le before mode

variable {p : Program} {le : Bool} {src dst : Bytes}

theorem observed (ok : p.test e d = true)
    (fromSource : Contents (record 1 e f) le src [p.value])
    (starting : Contents (record 1 d g) le dst [zero p.mode.target]) :
    Observed p.value p.mode.target (fresh 1 e f) (record 1 d g) le (merge src dst) p.mode := by
  have pair : Pair (fresh 1 e f) (record 1 d g) 1 1 :=
    TypedSetCopy.apart (by decide) (by decide)
  have read := TypedSetCopy.merge_source (dst:=dst) fromSource
  have initial := TypedSetCopy.merge_target (src:=src) starting
  obtain ⟨_,branch⟩ := Bool.and_eq_true_iff.mp ok
  by_cases accepted : p.mode = .between
  · rw [ite_eq_left accepted] at branch
    obtain ⟨same,cell⟩ := Bool.and_eq_true_iff.mp branch
    obtain ⟨last,run⟩ := transferred (xs:=[zero p.mode.target]) (ys:=[p.value])
      (i:=0) (x:=.undef) (d:=.nan) pair (of_decide_eq_true same) (show 0+1 ≤ 1 by decide)
      rfl rfl (Bool.and_eq_true_iff.mpr ⟨cell,rfl⟩) read
    have got : Observed p.value p.mode.target (fresh 1 e f) (record 1 d g) le (merge src dst) .between :=
      Observed.returned run (run.other (show secondary ≠ bufferId by decide))
      (fun call h fuel => run.fetch (show 1 ≤ 10 by decide) initial read pair.target.size (j:=0) rfl call h fuel)
    rw [← accepted] at got
    exact got
  rw [ite_eq_right accepted] at branch
  exact .threw accepted (mismatch_unchanged pair (of_decide_eq_true branch) _)
end JsProof.Test262.TypedSetContent
