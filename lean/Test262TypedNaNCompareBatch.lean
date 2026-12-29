import Test262TypedNaNCompareEffects
import Test262TypedNaNOriginPolicy

/-!
Place each fresh control in its own block. Prove both the creation
frame and preservation of the control when the sample is updated.
The proof quantifies over the old memory and the two encodings, so
neither payload equality nor a bulk buffer reset is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCompare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features)
open TypedArraySetup (factories)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes Update)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedStaticStore (record layout)
open TypedNaNCopy (Float Inputs nan count column Cases visits nan_at)
open TypedArrayWrite (fromView fromHeap)
open DataViews.Overlay (applyTo)
open TypedArrays.Ranges (Runs runs_iff)
open TypedArrayStates (firstId secondId bufferId)

def idAt (i : Nat) := firstId + 2*i
def placed (m : Method) (e : Element) (f : Factory) (i : Nat) : Witness :=
  let ref := control m e f
  {ref with id:=idAt i + 1, view:={ref.view with buffer:=idAt i}}

theorem separate (i : Nat) : idAt i ≠ bufferId :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : bufferId < firstId) (Nat.le_add_right _ _))

theorem fresh {i j : Nat} (diff : i ≠ j) : idAt i ≠ idAt j :=
  fun eq => diff (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel eq))

structure Passages (m : Method) (e : Element) (f : Factory) (le : Bool) (i : Nat)
    (controlLog sampleLog : History) : Prop where
  source : ∃ unplaced, Constructed m e f le unplaced ∧
    TypedNaNOrigin.Paired (control m e f) (placed m e f i) le unplaced controlLog
  copied : Writes (placed m e f i) le 0 (column 3) (column 3) [] controlLog
  stores : Stores m e f le sampleLog
  action : Action m e f le sampleLog

variable {m : Method} {e : Element} {f : Factory} {flags : Features} {le : Bool} {i : Nat}
  {controlLog sampleLog : History}

theorem prepared (is : Float e) (seen : f ∈ factories .mutable flags)
    (m : Method) (le : Bool) (i : Nat) :
    ∃ c s, Passages m e f le i c s := by
  obtain ⟨_,made⟩ := constructed is seen m le
  obtain ⟨_,copy,pair⟩ := TypedNaNOrigin.counterpart
    (a:=control m e f) (b:=placed m e f i) rfl
    made.writes .empty
  obtain ⟨_,log,action⟩ := stored is m f le
  exact ⟨_,_,⟨_,made,pair⟩,copy,log,action⟩

def allocated (mem : Bytes) (i : Nat) (cp : Encoding) (c : History) :=
  applyTo (DataViews.Fresh.allocate mem (idAt i)) cp c

def next (mem : Bytes) (i : Nat) (cp sp : Encoding) (c s : History) :=
  applyTo (allocated mem i cp c) sp s

structure Compared (m : Method) (e : Element) (f : Factory) (le : Bool)
    (i : Nat) (mem copied after : Bytes) : Prop where
  preserved : ∀ j, copied bufferId j = mem bufferId j
  unaffected : ∀ b, b ≠ bufferId → ∀ j, after b j = copied b j
  samples : Tested (sample m e f) le after m.width
  controls : Tested (placed m e f i) le after 3
  both : ∀ j, j < m.width → j < 3

theorem compared (route : Passages m e f le i controlLog sampleLog)
    (mem : Bytes) {cp sp : Encoding} (cc : Admits cp controlLog) (sc : Admits sp sampleLog) :
    Compared m e f le i mem (allocated mem i cp controlLog)
      (next mem i cp sp controlLog sampleLog) := by
  have size : (placed m e f i).length = some 3 := by
    obtain ⟨_,made,_⟩ := route.source
    exact made.size
  have small := Nat.le_trans (bounds m) (by decide : 3 ≤ 10)
  refine ⟨?_,fun _ ne => saved route.stores ne _ sp,?_,?_,
    fun _ hit => Nat.lt_of_lt_of_le hit (bounds m)⟩
  · intro j
    unfold allocated
    rw [saved route.copied (Ne.symm (separate i))]
    exact ite_eq_right (Ne.symm (separate i))
  · exact inspectedAfter (TypedStaticStore.length (Nat.le_trans small (by decide)) e f)
      small route.stores sc _ (fun _ => rfl)
  · exact inspectedAfter size (by decide) route.copied cc
      (DataViews.Fresh.allocate mem (idAt i)) (saved route.stores (separate i) _ sp)
end JsProof.Test262.TypedNaNCompare
