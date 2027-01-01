import JSiteDataStep

/-!
Descriptor completion and merge transport exactly the supplied values and
accessors. A field omitted by the source inherits its old value or a default.
This lemma concerns payloads only and does not give permission to redefine.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Objects.Properties
variable {s : T} {f : Fields} {d : Objects.Descriptor}

theorem FieldsOK.value_default (h : FieldsOK s f)
    {v : Objects.Value} (old : Value s (.val v)) : Value s (.val (f.value.getD v)) := by
  cases e : f.value with
  | none => exact old
  | some x => exact h.value x e

theorem FieldsOK.getter_default (h : FieldsOK s f)
    {g : Option Nat} (old : LiveAccessor s g) : LiveAccessor s (f.getter.getD g) := by
  cases e : f.getter with
  | none => exact old
  | some x => exact h.getter x e

theorem FieldsOK.setter_default (h : FieldsOK s f)
    {w : Option Nat} (old : LiveAccessor s w) : LiveAccessor s (f.setter.getD w) := by
  cases e : f.setter with
  | none => exact old
  | some x => exact h.setter x e

theorem FieldsOK.complete (h : FieldsOK s f) : ES5Descriptor s f.complete := by
  simp only [Fields.complete]
  split
  · exact ⟨h.getter_default (g:=none) trivial,h.setter_default (w:=none) trivial⟩
  · exact h.value_default (v:=.undef) (.primitive .undef)

theorem FieldsOK.merge (h : FieldsOK s f) (old : ES5Descriptor s d) :
    ES5Descriptor s (f.merge d) := by
  cases d with
  | data v w e c =>
    simp only [Fields.merge]
    split
    · exact ⟨h.getter_default (g:=none) trivial,h.setter_default (w:=none) trivial⟩
    · exact h.value_default old
  | accessor g w e c =>
    simp only [Fields.merge]
    split
    · exact h.value_default (v:=.undef) (.primitive .undef)
    · exact ⟨h.getter_default (g:=g) old.1,h.setter_default (w:=w) old.2⟩

theorem FieldsOK.without_accessors (h : FieldsOK s f) :
    FieldsOK s {f with getter:=none,setter:=none} :=
  ⟨by simp [Fields.valid,Fields.accessor],h.value,fun _ e => (nomatch e),fun _ e => (nomatch e)⟩

theorem FieldsOK.without_data (h : FieldsOK s f) :
    FieldsOK s {f with value:=none,writable:=none} :=
  ⟨rfl,fun _ e => (nomatch e),h.getter,h.setter⟩

theorem ES5Descriptor.full (h : ES5Descriptor s d) : FieldsOK s (Fields.full d) := by
  cases d with
  | data v w e c =>
    refine ⟨rfl,?_,fun _ z => (nomatch z),fun _ z => (nomatch z)⟩
    intro a eq
    cases eq
    exact h
  | accessor g w e c =>
    refine ⟨rfl,fun _ z => (nomatch z),?_,?_⟩
    · intro a eq
      cases eq
      exact h.1
    · intro a eq
      cases eq
      exact h.2

theorem ES5Descriptor.full_iff : FieldsOK s (Fields.full d) ↔ ES5Descriptor s d :=
  ⟨fun fields => (full_complete d) ▸ fields.complete,ES5Descriptor.full⟩

end JsProof.JSCert.Typed.Invariant
