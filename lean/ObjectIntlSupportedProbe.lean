import ObjectIntlSupportedArray
import ObjectForInWalk
import ObjectDelete
import ObjectArrayDescriptor

/-!
The destructive path in test262/propertyHelper.js for one selected
English tag. The enumerable property is found on the very first step.
The write probe restores its old value. The configurability check
deletes it, so the loop's next guard reads length on a sparse array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SupportedAll
open Values (Text)
open Filter (Memory State noArguments)
open Options (ascii)
open Canonical (Tags output)
open Assign (lengthKey indexKey)
open Locales (text)
open JsProof.Objects.ForIn (Step Walk still)

def tag := ascii "en"
def initial := result noArguments .absent [tag]
def id := (done noArguments .absent [tag]).nodes.length
def probe := ascii "unlikelyValue"
def obj (t : Text) := output 5 [t]
def slot := indexKey 0
def changed := initial.setNode id (obj probe)
def erased := initial.setNode id ((obj tag).erase slot)
def len : Descriptor := .data (ArrayCallback.indexValue 1) true false false

structure Wrote (h t : Memory) (prev next : Text) : Prop where
  current : h.node id = some (obj prev)
  write : ∀ call, Set call h id slot (text next) (.object id) 1 (.normal true,t)
  array : Arrays.Element (obj prev) 1 true slot {value:=some (text next)} (obj next)
  updated : t.node id = some (obj next)
  read : ∀ call, Get call t id slot (.object id) 1 (.normal (text next),t)

theorem go : Wrote initial changed tag probe :=
  ⟨rfl,fun _ => set_iff.mpr rfl,Arrays.element_iff.mp rfl,rfl,fun _ => get_iff.mpr rfl⟩

theorem restore : Wrote changed initial probe tag :=
  ⟨rfl,fun _ => set_iff.mpr rfl,Arrays.element_iff.mp rfl,rfl,fun _ => get_iff.mpr rfl⟩

structure IndexProbe : Prop where
  name : slot = .string [48]
  has : (obj tag).own slot = some (.fresh (text tag))
  visible : ∃ next, Step initial (ForIn.start id) (.emit [48] next)
  unequal : tag ≠ probe
  write : Wrote initial changed tag probe
  restore : Wrote changed initial probe tag
  deleted : Deletion.Removed initial id slot (.normal true,erased)
  lost : (erased.node id).bind (fun o => o.own slot) = none

theorem index : IndexProbe := by
  have visible : Step initial (ForIn.start id)
      (.emit [48] ((ForIn.start id).mark [48] [ascii "length"])) :=
    ForIn.step_iff.mp rfl
  exact ⟨rfl,rfl,⟨_,visible⟩,by decide,go,restore,Deletion.remove_iff.mp rfl,rfl⟩

structure LengthProbe : Prop where
  reread : ∀ call, Get call erased id lengthKey (.object id) 1
    (.normal (ArrayCallback.indexValue 1),erased)
  own : (erased.node id).bind (fun o => o.own lengthKey) = some len
  descriptor : ResolvedRequest.Data erased id lengthKey (ArrayCallback.indexValue 1) false false
  hidden : Walk still erased (ForIn.start id) [] erased
  locked : Deletion.Removed erased id lengthKey (.normal false,erased)

theorem length : LengthProbe :=
  ⟨fun _ => get_iff.mpr rfl,rfl,ResolvedRequest.data (o:=(obj tag).erase slot) rfl rfl,
    ForIn.sound (fuel:=10) rfl,Deletion.remove_iff.mp rfl⟩

end JsProof.Objects.Intl.SupportedAll
