import Test262AccessorSurfaceSlots

/-! Reading a descriptor materializes an ordinary object without calling
its getter. Subsequent helper operations target the original holder.
The optional write trial is only available on Symbol.species, whose
built-in getter returns its receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AccessorSurface
open Objects
open Assignments (ascii)
open IntrinsicOwn (Reads Fresh Part)

structure Snapshot (s : Slot) (h : Heap Unit) (j : ObjectId) : Prop where
  returned : IntrinsicOwn.getOwnDescriptor (initial s) 1 0 s.key = some (.normal (.object j),h)
  fresh : Fresh (initial s) h 0 j getterDesc
  getter : Reads h j Part.getter.key (.object 2)
  setter : Reads h j Part.setter.key .undef
  method : h.node 2 = some s.function
  holder : h.node 1 = some s.holder
  own : s.holder.own s.key = some getterDesc

theorem snapshot {s : Slot} (g : s.getter = true) : ∃ h j, Snapshot s h j := by
  obtain ⟨node,own⟩ := installed s
  rw [accessor g] at own
  obtain ⟨j,h,result,made⟩ := IntrinsicOwn.returned node own 0
  have fn : (initial s).node 2 = some s.function := rfl
  exact ⟨h,j,result,made,made.read (f:=.getter) rfl,made.read (f:=.setter) rfl,
    made.preserves fn,made.preserves node,own⟩

variable {s : Slot} {h : Heap Unit} {j : ObjectId}

theorem getter_hidden {o : Object} {k : Key} (holder : h.node 1 = some o)
    (own : o.own k = some getterDesc) : ¬ Properties.Enumerates h 1 k := by
  intro visible
  cases visible with
  | own node hit yes =>
    cases Option.some.inj (holder.symm.trans node)
    cases Option.some.inj (own.symm.trans hit)
    cases yes
  | parent node missing =>
    cases Option.some.inj (holder.symm.trans node)
    rw [own] at missing
    cases missing

def trial := Objects.Value.primitive (.text (ascii "unlikelyValue"))

def receiver : Calls Unit := fun fn this _ t =>
  if fn == 2 then (.normal this,t) else (.typeError,t)

def SpeciesWrite (s : Slot) (h : Heap Unit) :=
  s.species = true ∧
    Get receiver h 1 s.key (.object 1) 1 (.normal (.object 1),h) ∧
    Properties.WriteProbe receiver h 1 s.key (.object 1) trial false h

theorem Snapshot.species_write (snap : Snapshot s h j) (used : s.species = true) :
    SpeciesWrite s h := by
  have old : Get receiver h 1 s.key (.object 1) 1 (.normal (.object 1),h) :=
    ⟨_,.own snap.holder snap.own,.getter⟩
  exact ⟨used,old,h,.object 1,⟨_,.own snap.holder snap.own,.missing⟩,old,rfl,.inr ⟨rfl,rfl⟩⟩

def Observed (s : Slot) (write : Bool) :=
  ∃ h j, Snapshot s h j ∧ ¬ Properties.Enumerates h 1 s.key ∧
    (write = true → SpeciesWrite s h) ∧
    ∃ t o, Properties.delete h 1 s.key = some (.normal true,t) ∧
      t.node 1 = some o ∧ o.own s.key = none

theorem observe (g : s.getter = true) {write : Bool} (allowed : write = true → s.species = true) :
    Observed s write := by
  obtain ⟨h,j,snap⟩ := snapshot g
  exact ⟨h,j,snap,getter_hidden snap.holder snap.own,fun yes => snap.species_write (allowed yes),_,_,
    Properties.delete_present snap.holder snap.own rfl⟩

end JsProof.Test262.AccessorSurface
