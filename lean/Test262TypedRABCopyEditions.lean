import Test262TypedRABCopyRun

/-!
The original and refreshed lengths differ in a single overlapping
copy. Test262 follows ECMA-262 2026. Under the 2025 algorithm the
last destination byte is already beyond the bound, so that walk
finishes without a write. Stable-length calls agree in either edition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorStable (Rule Writes empty)
open IteratorSearch (Edit argument start update)
open ArrayRange (Copy)
open TypedArrays.Ranges (Request Runs live original copy25 copy26)
open TypedArrays.Ranges (editions unclipped ascending25 descendingFirst truncation25)

theorem unchanged (v : TypedArrays.View) {t s k n : Nat} (limit : k ≤ n) (h : Bytes) :
    copy25 v (.make n t s k) n h = copy26 v (.make n t s k) n h :=
  editions _ _ _ _ (unclipped limit)

def overlap := Copy.make 4 2 1 4
def clipped := (updated (empty 4)).after 3
def sequence (i : Nat) := Datum.number (.ofNat i)
def oldResult := [sequence 0,sequence 1,sequence 2]
def newResult := [sequence 0,sequence 1,sequence 1]

def shorter := Scenario.mk false false 3 2 []

theorem overlap_plan : classify shorter (updated (empty 4)) ⟨.target,1,none⟩ =
    some (some overlap) := by kernel_rfl

theorem stops (e : Element) (h : Bytes) :
    copy25 (tracking.view e) overlap 3 h = h :=
  (truncation25 (v:=tracking.view e) (c:=overlap) (n:=3) (h:=h)
    (by cases e <;> kernel_rfl) (by decide)).2

def old (e : Element) (b : Block) := {b with data:=copy25 (tracking.view e) overlap 3 b.data}

structure Difference (e : Element) (le : Bool) (b : Block) : Prop where
  previous : Observation clipped e le (old e b) oldResult
  recent : Observation (moved clipped overlap) e le (written e b overlap 3) newResult
  prevented : ¬ Observation clipped e le (old e b) newResult
  differs : ForOf.Resize.load e le 2 (old e b) ≠ ForOf.Resize.load e le 2 (written e b overlap 3)

set_option exponentiation.threshold 4096 in
theorem contrast {e : Element} {le : Bool} {b : Block} (image : Image e le clipped b) :
    Difference e le b := by
  have prior : old e b = b := by unfold old;rw [stops]
  have later := copied image overlap
  constructor
  · rw [prior]
    exact observed_all image
  · exact observed_all later
  · intro impossible
    have eq : oldResult = newResult := impossible.same
    exact (by decide : oldResult ≠ newResult) eq
  · rw [prior]
    intro same
    have left := (observed_all image).data 2 (by decide)
    have right := (observed_all later).data 2 (by decide)
    have bad : some (Number.ofNat 2) = some (Number.ofNat 1) :=
      (left.symm.trans (congrArg ForOf.Resize.observed same)).trans right
    exact (by decide : some (Number.ofNat 2) ≠ some (Number.ofNat 1)) bad

theorem reachable (e : Element) (le : Bool) :
    ∃ b t, Writes e le .linear 0 4 (empty 4) (extent e 4 zeros) b ∧
      Hook shorter (updated (empty 4)) e le b t ∧ Difference e le t := by
  obtain ⟨b,ran,pre⟩ := IteratorStable.rewrite_cells (r:=.linear)
    (IteratorStable.empty_image e le (by decide : 4 ≤ 8)) (i:=0) (n:=4) (by decide)
  obtain ⟨t,hook⟩ := hooked (r:=shorter) (by decide) pre
  exact ⟨b,t,ran,hook,contrast hook.after⟩
end JsProof.Test262.TypedRABCopy
