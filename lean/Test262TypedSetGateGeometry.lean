import Test262TypedSetGateRealm

/-!
The abstract gate uses just the brand and the live length. Each
observation is proved equal to the concrete slot lookup for both views,
all element kinds, optional tracking factories and both byte orders.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedArrays (Slots Observe)
open TypedArrays.Transfer (inspect inspect_iff branded)
open TypedArrayFamily (projection address)
open TypedArrayBrands (Entry resolve)
open TypedArrayBrands (enter)

def method : Entry := ⟨23,.prototype,"set",1,.slot⟩

def Lookup (l : Layout) (cap : TypedArrays.Capacity) : Prop :=
  let h := projection l.kind .prototype (.named "set")
  let k := TypedArrayProperties.propertyKey (.named "set")
  (∀ fn : Calls Unit, Get fn h (address .prototype l.kind) k target 2
    (.normal (.object method.id),h)) ∧
  ∀ args, TypedArrayBrands.call (l.store cap) (.object method.id) target args =
    enter (l.store cap) target args .slot

theorem lookup (l : Layout) (cap : TypedArrays.Capacity) : Lookup l cap := by
  have installed : resolve .prototype "set" = some method := rfl
  exact ⟨(TypedArrayStates.inherited_method installed l cap []).1,
    fun xs => (TypedArrayStates.inherited_method installed l cap xs).2⟩

def sample (family : Family) (xs : Column) : Sample := ⟨family,true,false,false,xs⟩

def validates (family : Family) (c : Call) :=
  (sample family c.initial).check &&
  match c.source.typedCells with
  | some ys => (sample family ys).check
  | none => true

def layout (xs : Column) (e : Element) (f : Factory) :=
  (TypedArraySetup.Request.via xs.length).layout e f

def secondary := bufferId+4

def slots (c : Call) (e : Element) (f : Factory) : Slots := fun i =>
  if i = targetId then some (layout c.initial e f).view
  else if i = Id.typedSrc then
    c.source.typedCells.map fun ys => {(layout ys e f).view with buffer:=secondary}
  else none

def load (c : Call) (e : Element) : Observe := fun id =>
  if id = bufferId then .live (c.initial.length*e.bytes)
  else if id = secondary then .live ((c.source.typedCells.getD []).length*e.bytes)
  else .detached

structure Represents (family : Family) (c : Call) (e : Element) (f : Factory) : Prop where
  linked : Lookup (layout c.initial e f) (.live (c.initial.length*e.bytes))
  separate : Id.typedSrc ≠ targetId ∧ secondary ≠ bufferId
  targetReady : ∀ le, ∃ mem, Prepared (sample family c.initial) e f le mem
  sourceReady : ∀ ys, c.source.typedCells = some ys →
    ∀ le, ∃ mem, Prepared (sample family ys) e f le mem
  brand : ∀ i, (ops family c).has i = branded (slots c e f) i
  observed : ∀ h i, (ops family c).info h i = inspect (slots c e f) (load c e) i

variable {family : Family} {e : Element} {f : Factory} {half : Bool}
  {c : Call} {flags : Features}

theorem content (single : family ≠ .all) (seen : e ∈ family.elements half) :
    TypedArrays.Species.big e = isBig family := by
  have hit := ((Family.admitted _ _ _).mp seen).1
  cases family with
  | all => exact False.elim (single rfl)
  | numeric | big => cases e <;> first | rfl | cases hit

theorem length {xs : Column} (ok : (sample family xs).check = true)
    (seen : e ∈ family.elements half) (f : Factory) :
    ((layout xs e f).record (.live (xs.length*e.bytes))).length = some xs.length := by
  have hit := (Family.admitted family e true).mpr
    ⟨((Family.admitted family e half).mp seen).1,.inl rfl⟩
  have all := (Bool.and_eq_true_iff.mp ok).2
  have each := (Values.checked_all _ _).mp all e hit
  exact TypedArrayIndex.length (s:=sample family xs) (k:=e) (Bool.and_eq_true_iff.mp each).1 f

theorem rebase {a b : ObjectId} {v : TypedArrays.View} {cap : TypedArrays.Capacity}
    (buffer : ObjectId) :
    (Witness.mk a {v with buffer:=buffer} cap).length = (Witness.mk b v cap).length := rfl

theorem represented (single : family ≠ .all) (ok : validates family c = true)
    (seen : e ∈ family.elements half) (selected : f ∈ factories .mutable flags) :
    Represents family c e f := by
  obtain ⟨d,s⟩ := Bool.and_eq_true_iff.mp ok
  have ready : ∀ xs, c.source.typedCells = some xs → (sample family xs).check = true := by
    intro xs eq
    rw [eq] at s
    exact s
  refine ⟨lookup _ _,⟨by decide,by decide⟩,fun le =>
    TypedArrayIndex.prepared (s:=sample family c.initial) (flags:=flags) d seen selected le,
    fun ys atY le => TypedArrayIndex.prepared (s:=sample family ys) (flags:=flags)
      (ready ys atY) seen selected le,?_,?_⟩
  · intro i
    change (info family c i).isSome = (slots c e f i).isSome
    unfold info slots
    by_cases main : i = targetId
    · rw [ite_eq_left main,ite_eq_left main];rfl
    rw [ite_eq_right main,ite_eq_right main]
    by_cases src : i = Id.typedSrc
    · rw [ite_eq_left src,ite_eq_left src]
      cases c.source.typedCells <;> rfl
    rw [ite_eq_right src,ite_eq_right src];rfl
  · intro h i
    change info family c i = inspect _ _ _
    by_cases main : i = targetId
    · subst i
      rw [info,ite_eq_left rfl]
      apply Eq.symm
      apply inspect_iff.mpr
      exact ⟨(layout c.initial e f).view,rfl,length d seen f,content single seen⟩
    rw [info,ite_eq_right main]
    by_cases src : i = Id.typedSrc
    · subst i
      rw [ite_eq_left rfl]
      cases select : c.source.typedCells with
      | none => rw [inspect,slots,ite_eq_right main,ite_eq_left rfl,select];rfl
      | some ys =>
        apply Eq.symm
        change inspect _ _ _ = some ⟨ys.length,isBig family⟩
        apply inspect_iff.mpr
        refine ⟨{(layout ys e f).view with buffer:=secondary},?_,?_,content single seen⟩
        · rw [slots,ite_eq_right main,ite_eq_left rfl,select];rfl
        · change (Witness.mk _ _ (load c e secondary)).length = some ys.length
          rw [load,ite_eq_right (show secondary ≠ bufferId by decide),ite_eq_left rfl,select]
          exact length (ready ys select) seen f
    rw [ite_eq_right src,inspect,slots,ite_eq_right main,ite_eq_right src];rfl
end JsProof.Test262.TypedSetGate
