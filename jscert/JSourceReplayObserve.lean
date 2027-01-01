import JSourceReplayMiss

/-! Classify a Test262 observation of an unmodified String instance.
Both outcomes provide the actual descriptor on the observed object
and derivations of the complete own-property request in both models. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


def StringReplay.resolved : Assertion → Option Text
  | .same q _ => q.key
  | .verify name .. => some name

def StringReplay.value (p : Setup) : Assertion → Option Datum
  | .same _ v => some v
  | .verify name .. => (probeUnit p.text name).map fun u => .text [u]

def StringReplay.accepts (a : Assertion) : Bool :=
  match StringReplay.resolved a with
  | none => false
  | some name =>
    match StringIndex.index (.string name) with
    | some i => StringReplay.canonical i
    | none => match a with
      | .verify .. => false
      | .same _ v => decide (v = .undef) && decide (Key.string name ≠ Assign.lengthKey) &&
        StringReplay.valid name && StringReplay.different name

structure StringReplay.Seen (p : Setup) (a : Assertion)
    (name : Text) (value : Datum) (d : Option Descriptor) : Prop where
  sourceKey : StringReplay.resolved a = some name
  sourceValue : StringReplay.value p a = some value
  descriptor : ∃ o, p.after.node freshId = some o ∧ o.own (.string name) = d
  yields : ByteIndex.Yields d value
  pair : StringReplay.Lookup p.text name d
  byteProjection : ∀ i, StringIndex.index (.string name) = some i →
    ByteIndex.Matched p i value d

def StringReplay.Agreement (p : Setup) (a : Assertion) : Prop :=
  ByteIndex.Checked p a ∧ ∃ k v d, StringReplay.Seen p a k v d

variable {p : Setup} {name : Text} {v : Datum} {d : Option Descriptor} {i : Nat}
  {a : Assertion} {q : Subscript}

theorem StringReplay.Seen.unique {other : Text} {w : Datum} {e : Option Descriptor}
    (one : StringReplay.Seen p a name v d) (two : StringReplay.Seen p a other w e) :
    name = other ∧ v = w ∧ d = e := by
  have eq := Option.some.inj (one.sourceKey.symm.trans two.sourceKey)
  subst other
  obtain ⟨x,hx,dx⟩ := one.descriptor
  obtain ⟨y,hy,dy⟩ := two.descriptor
  have eobj := Option.some.inj (hx.symm.trans hy)
  subst y
  exact ⟨rfl, Option.some.inj (one.sourceValue.symm.trans two.sourceValue), dx.symm.trans dy⟩

theorem StringReplay.seen_index (small' : i < Arrays.maxLength) (key : Key.string name = Assign.indexKey i)
    (resolved : StringReplay.resolved a = some name)
    (value : StringReplay.value p a = some v)
    (same : ByteIndex.Matched p i v d) : StringReplay.Seen p a name v d := by
  refine ⟨resolved,value,?_,same.value,StringReplay.matched key same,?_⟩
  · rw [key]; exact same.observed
  · intro j h
    have unique := Option.some.inj (h.symm.trans (StringIndex.index_iff.mpr ⟨small',key⟩))
    exact unique.symm ▸ same

def StringReplay.Separate (p : Setup) (name : Text) : Prop :=
  ∀ k d, p.write = some (k,d) → name ≠ k

theorem StringReplay.separate_index (apart : StringReplay.Separate p name)
    (key : Key.string name = Assign.indexKey i) : ByteIndex.Unwritten p i := by
  intro k d wrote same
  exact apart k d wrote (Key.string.inj (key.trans same))

theorem StringReplay.seen_absence (made : Created p.text)
    (plain : StringReplay.Separate p name) (key : q.key = some name)
    (miss : StringIndex.index (.string name) = none)
    (apart : Key.string name ≠ Assign.lengthKey) (ok : Text.Valid name)
    (changed : StringReplay.different name = true) :
    StringReplay.Seen p (.same q .undef) name .undef none := by
  refine ⟨key,rfl,?_,.absent,StringReplay.absence made.valid ok changed,?_⟩
  · have base : (StringIndex.base (some Family.string.proto) p.text).own (.string name) = none := by
      change (if Key.string name = Assign.lengthKey then some _ else none) = _
      exact ite_eq_right apart
    have old : (Receiver.string p.text).node.own (.string name) = none := by
      rw [made.exotic,StringIndex.own,base]
      change StringIndex.property p.text (.string name) = none
      rw [StringIndex.property,miss]
      rfl
    rw [Setup.after]
    cases w : p.write with
    | none => exact ⟨_,made.lookup,old⟩
    | some pair =>
      obtain ⟨k,d⟩ := pair
      have ne : Key.string name ≠ .string k := fun eq => plain k d w (Key.string.inj eq)
      exact ⟨_,Heap.node_setNode made.lookup _,(Object.own_put_other _ ne _).trans old⟩
  · intro j eq
    rw [miss] at eq
    contradiction

theorem StringReplay.same (made : Created p.text)
    (sep : ∀ name, q.key = some name → StringReplay.Separate p name)
    (checked : ByteIndex.Checked p (.same q v))
    (accepted : StringReplay.accepts (.same q v) = true) :
    StringReplay.Agreement p (.same q v) := by
  refine ⟨checked,?_⟩
  obtain ⟨k,answer,_,all⟩ := checked
  have key := StringReplay.key_iff.mpr answer
  have plain := sep k key
  simp only [StringReplay.accepts,StringReplay.resolved,key] at accepted
  cases parsed : StringIndex.index (.string k) with
  | none =>
    rw [parsed] at accepted
    simp only [Bool.and_eq_true,decide_eq_true_iff,StringReplay.valid_iff] at accepted
    obtain ⟨⟨⟨rfl,ne⟩,valid⟩,changed⟩ := accepted
    exact ⟨k,.undef,none,StringReplay.seen_absence made plain key parsed ne valid changed⟩
  | some i =>
    rw [parsed] at accepted
    have arith := (StringReplay.canonical_iff i).mp accepted
    obtain ⟨small,eq⟩ := StringIndex.index_iff.mp parsed
    cases all i small eq with
    | inl found =>
      exact ⟨k,v,_,StringReplay.seen_index small eq key rfl (found.full arith)⟩
    | inr ordinary =>
      exact False.elim (StringReplay.separate_index plain eq _ _ ordinary.field rfl)

theorem StringReplay.verify {w e c : Bool} (made : Created p.text)
    (checked : ByteIndex.Checked p (.verify name w e c))
    (accepted : StringReplay.accepts (.verify name w e c) = true) :
    StringReplay.Agreement p (.verify name w e c) := by
  refine ⟨checked,?_⟩
  obtain ⟨_,_,_,i,u,eq,inside,seen,bridge⟩ := ByteIndex.checked_verify checked
  have small := Nat.lt_of_lt_of_le inside made.size
  have index := StringIndex.index_iff.mpr ⟨small,eq⟩
  simp only [StringReplay.accepts,StringReplay.resolved,index] at accepted
  have same := bridge ((StringReplay.canonical_iff i).mp accepted)
  refine ⟨name,.text [u],_,StringReplay.seen_index small eq rfl ?_ same⟩
  have own : StringIndex.property p.text (.string name) = some (StringIndex.data u) := by
    have found := seen.found
    rw [made.exotic,StringIndex.own,eq,StringIndex.base_separate made.size _ i inside] at found
    rw [eq]
    exact found
  rw [StringReplay.value,probeUnit,own]
  rfl

theorem StringReplay.observation (made : Created p.text) (plain : p.write = none)
    (checked : ByteIndex.Checked p a) (accepted : StringReplay.accepts a = true) :
    StringReplay.Agreement p a := by
  cases a with
  | same =>
    apply StringReplay.same made _ checked accepted
    intro _ _ _ _ w
    rw [plain] at w
    contradiction
  | verify => exact StringReplay.verify made checked accepted


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.Seen.unique
#print axioms JsProof.JSCert.Source.StringReplay.seen_index
#print axioms JsProof.JSCert.Source.StringReplay.separate_index
#print axioms JsProof.JSCert.Source.StringReplay.seen_absence
#print axioms JsProof.JSCert.Source.StringReplay.same
#print axioms JsProof.JSCert.Source.StringReplay.verify
#print axioms JsProof.JSCert.Source.StringReplay.observation
