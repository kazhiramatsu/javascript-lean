import Test262StackProbeMemory
import ObjectDefineProperty
import ObjectArrayCreate

/-!
The getter is quantified over a fresh choice of rendering at every use. Each preserved receiver retains both its descriptor lookup and its brand after subsequent fresh allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackNative
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

structure Extends (h t : Store) : Prop where
  size : h.nodes.length ≤ t.nodes.length
  keeps : ∀ i o, h.node i = some o → t.node i = some o
  brand : ∀ i, i < h.nodes.length → isError t (.object i) = isError h (.object i)

theorem Extends.refl (h : Store) : Extends h h :=
  ⟨Nat.le_refl _,fun _ _ p => p,fun _ _ => rfl⟩

theorem Extends.trans (a : Extends h u) (b : Extends u t) : Extends h t :=
  ⟨Nat.le_trans a.size b.size,fun _ _ p => b.keeps _ _ (a.keeps _ _ p),
   fun i lt => (b.brand i (Nat.lt_of_lt_of_le lt a.size)).trans (a.brand i lt)⟩

theorem Extends.add (h : Store) (b : Bool) (o : Object) : Extends h (place h b o).2 := by
  have le : h.nodes.length ≤ (h.nodes ++ [o]).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  exact ⟨by cases b <;> exact le,fun _ _ seen => ErrorIdentity.place_preserves b o seen,
    fun _ old => ErrorIdentity.old_brand h b o old⟩

theorem frameEdit (ready : Frame h) (fresh : start.nodes.length ≤ i) (o : Object) :
    Frame (h.setNode i o) := by
  have size : (h.setNode i o).nodes.length = h.nodes.length := List.length_set
  refine ⟨?_,ready.old,?_,?_⟩
  · intro j marked
    rw [size]; exact ready.live _ marked
  · rw [size];exact ready.size
  · intro j obj seen
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Heap.node_lt seen) fresh)
    exact (h.node_setNode_other ne o).trans (ready.keeps _ _ seen)

theorem inheritStack {h : Store} (search : Search h i key n (some ⟨home,Realm.local_.desc⟩))
    (render : Render) (v : V) :
    Get (callbacks render) h i key v n (getStack render h v) :=
  ⟨_,search,.getter⟩

theorem hasString {h : Store} (yes : isError h (.object i) = true) (render : Render) :
    getStack render h (.object i) = (.normal (text (render h i)),h) := by
  rw [getStack,yes];rfl

theorem noString {h : Store} (no : isError h (.object i) = false) (render : Render) :
    getStack render h (.object i) = (.normal .undef,h) := by
  rw [getStack,no];rfl

theorem brandGet {h : Store} (search : Search h i key n (some ⟨home,Realm.local_.desc⟩))
    (yes : isError h (.object i) = true) (render : Render) :
    Get (callbacks render) h i key (.object i) n (.normal (text (render h i)),h) := by
  rw [← hasString yes]
  exact inheritStack search _ _

theorem unbrandedGet {h : Store} (search : Search h i key n (some ⟨home,Realm.local_.desc⟩))
    (no : isError h (.object i) = false) (render : Render) :
    Get (callbacks render) h i key (.object i) n (.normal .undef,h) := by
  rw [← noString no]
  exact inheritStack search _ _

theorem keepLookup {h t : Store} (growth : Extends h t) (seen : Search h i k n hit) :
    Search t i k n hit := by
  induction seen with
  | own node slot => exact .own (growth.keeps _ _ node) slot
  | missing node no root => exact .missing (growth.keeps _ _ node) no root
  | parent node no next _ ih => exact .parent (growth.keeps _ _ node) no next ih

theorem corePrototypes (ready : Frame h) (k : ErrorIdentity.Kind) :
    Get unused h (Target.here.ctor k) prototypeKey (.object (Target.here.ctor k)) 1
      (.normal (.object (Target.here.proto k)),h) ∧
    isError h (.object (Target.here.proto k)) = false := by
  have seen : h.node (Target.here.ctor k) = some (Target.here.functionObject k) := by
    apply ready.keeps
    cases k with
    | basic f => cases f <;> rfl
    | aggregate | suppressed => rfl
  refine ⟨⟨_,.own seen rfl,.data⟩,ready.old _ ?_⟩
  cases k with
  | basic f => cases f <;> decide
  | aggregate | suppressed => decide

theorem accessPrototypes (ready : Frame h) (r : Render) (k : ErrorIdentity.Kind) :
    getStack r h (.object (Target.here.proto k)) = (.normal .undef,h) :=
  noString (corePrototypes ready k).2 r

end JsProof.Test262.StackNative
