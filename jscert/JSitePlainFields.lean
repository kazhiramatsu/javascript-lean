import JSitePlainProgram

/-! A field list can contain an optional value. All conversion, update
and completion paths below retain, clear, or replace it with input data.
Getter and setter slots store object identities or undefined. -/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {f : Properties.Fields} {d : Descriptor} {v : Objects.Value} {x : T}

theorem Fields.stays (h : Fields f) {g : Properties.Fields} (eq : g.value = f.value) :
    Fields g := by
  intro v hv
  rw [eq] at hv
  exact h v hv

theorem Fields.default (h : Fields f) (fallback : Data v) :
    Data (f.value.getD v) := by
  cases e : f.value with
  | none => exact fallback
  | some x => exact h x e

theorem Fields.replace {v : Objects.Value} (h : Data v) (eq : f.value = some v) : Fields f := by
  intro y hy
  rw [eq] at hy
  cases hy
  exact h

theorem Property.full (h : Property d) : Fields (.full d) := by
  cases d with
  | data => exact Fields.replace h rfl
  | accessor => intro _ eq; cases eq

theorem Fields.complete (h : Fields f) : Property f.complete := by
  unfold Properties.Fields.complete
  dsimp only
  split
  · trivial
  · exact h.default (v:=.undef) trivial

theorem Fields.merge (h : Fields f) (old : Property d) : Property (f.merge d) := by
  cases d with
  | data v _ _ _ =>
    unfold Properties.Fields.merge
    dsimp only
    split
    · trivial
    · exact h.default (v:=v) old
  | accessor =>
    unfold Properties.Fields.merge
    dsimp only
    split
    · exact h.default (v:=.undef) trivial
    · trivial

theorem accFree (i : Option Nat) : Free (acc i) := by cases i <;> trivial

theorem make_attributes_accessor_get_1 (a : E .t_attributes_accessor)
    (ok : (F.attributes_accessor_get_1 a).val.ok = true) :
    Free (F.attributes_accessor_get_1 a).val := by
  obtain ⟨g,_,_,_,eq⟩ := Stored.typed a.property (Site.first (Site.inputs "attributes_accessor_get" [a.val] ok))
  exact produced (k:="attributes_accessor_get") (xs:=[a.val]) (y:=acc g)
    r87 (by rw [eq]; rfl) (accFree g)

theorem make_attributes_accessor_set_1 (a : E .t_attributes_accessor)
    (ok : (F.attributes_accessor_set_1 a).val.ok = true) :
    Free (F.attributes_accessor_set_1 a).val := by
  obtain ⟨_,s,_,_,eq⟩ := Stored.typed a.property (Site.first (Site.inputs "attributes_accessor_set" [a.val] ok))
  exact produced (k:="attributes_accessor_set") (xs:=[a.val]) (y:=acc s)
    r92 (by rw [eq]; rfl) (accFree s)

theorem make_attributes_data_value_1 (a : E .t_attributes_data)
    (ok : (F.attributes_data_value_1 a).val.ok = true) (h : Free a.val) :
    Free (F.attributes_data_value_1 a).val := by
  obtain ⟨v,_,_,_,eq⟩ := Stored.typed a.property (Site.first (Site.inputs "attributes_data_value" [a.val] ok))
  rw [eq] at h
  exact produced (k:="attributes_data_value") (xs:=[a.val]) (y:=.val v)
    r103 (by rw [eq]; rfl) h

theorem make_attributes_data_intro_4 (a : E .t_value) (w e c : E .t_bool)
    (ok : (F.attributes_data_intro_4 a w e c).val.ok = true) (h : Free a.val) :
    Free (F.attributes_data_intro_4 a w e c).val := by
  obtain ⟨v,eq⟩ := Stored.typed a.property (Site.first
    (Site.inputs "attributes_data_intro" [a.val,w.val,e.val,c.val] ok))
  rw [eq] at h
  exact produced (k:="attributes_data_intro") (xs:=[a.val,w.val,e.val,c.val])
    (y:=.attr (.data v (w.val==yes) (e.val==yes) (c.val==yes))) r97 (by rw [eq]; rfl) h

theorem make_attributes_data_intro_all_true_1 (a : E .t_value)
    (ok : (F.attributes_data_intro_all_true_1 a).val.ok = true) (h : Free a.val) :
    Free (F.attributes_data_intro_all_true_1 a).val := by
  obtain ⟨v,eq⟩ := Stored.typed a.property (Site.first (Site.inputs "attributes_data_intro_all_true" [a.val] ok))
  rw [eq] at h
  exact produced (k:="attributes_data_intro_all_true") (xs:=[a.val]) (y:=.attr (.fresh v))
    r98 (by rw [eq]; rfl) h

theorem make_attributes_data_intro_constant_1 (a : E .t_value)
    (ok : (F.attributes_data_intro_constant_1 a).val.ok = true) (h : Free a.val) :
    Free (F.attributes_data_intro_constant_1 a).val := by
  obtain ⟨v,eq⟩ := Stored.typed a.property (Site.first (Site.inputs "attributes_data_intro_constant" [a.val] ok))
  rw [eq] at h
  exact produced (k:="attributes_data_intro_constant") (xs:=[a.val]) (y:=.attr (.data v false false false))
    r99 (by rw [eq]; rfl) h

theorem make_attributes_data_of_descriptor_1 (a : E .t_descriptor)
    (ok : (F.attributes_data_of_descriptor_1 a).val.ok = true) (h : Free a.val) :
    Free (F.attributes_data_of_descriptor_1 a).val := by
  obtain ⟨f,eq⟩ := Stored.typed a.property (Site.first (Site.inputs "attributes_data_of_descriptor" [a.val] ok))
  rw [eq, Free] at h
  let g := {f with getter := none, setter := none}
  exact produced (k:="attributes_data_of_descriptor") (xs:=[a.val]) (y:=.attr g.complete)
    r102 (by rw [eq]; rfl) (Fields.complete (f:=g) (h.stays rfl))

theorem make_attributes_data_with_value_2 (a : E .t_attributes_data) (y : E .t_value)
    (ok : (F.attributes_data_with_value_2 a y).val.ok = true) (h : Free y.val) :
    Free (F.attributes_data_with_value_2 a y).val := by
  have hs := Site.inputs "attributes_data_with_value" [a.val,y.val] ok
  obtain ⟨old,w,e,c,eq⟩ := Stored.typed a.property (Site.first hs)
  obtain ⟨v,ev⟩ := Stored.typed y.property (Site.first (Site.rest hs))
  rw [ev] at h
  exact produced (k:="attributes_data_with_value") (xs:=[a.val,y.val]) (y:=.attr (.data v w e c))
    r104 (by rw [eq,ev]; rfl) h

theorem make_attributes_with_configurable_2 (a : E .t_attributes) (b : E .t_bool)
    (ok : (F.attributes_with_configurable_2 a b).val.ok = true) (h : Free a.val) :
    Free (F.attributes_with_configurable_2 a b).val := by
  obtain ⟨d,eq⟩ := Stored.typed a.property (Site.first
    (Site.inputs "attributes_with_configurable" [a.val,b.val] ok))
  rw [eq, Free] at h
  let g : Properties.Fields := {configurable := b.val.bool?}
  have data : Fields g := by intro _ e; cases e
  exact produced (k:="attributes_with_configurable") (xs:=[a.val,b.val]) (y:=.attr (g.merge d))
    r110 (by rw [eq]; rfl) (data.merge h)

theorem make_attributes_update_2 (a : E .t_attributes) (b : E .t_descriptor)
    (ok : (F.attributes_update_2 a b).val.ok = true) (h : Free a.val) (new : Free b.val) :
    Free (F.attributes_update_2 a b).val := by
  have hs := Site.inputs "attributes_update" [a.val,b.val] ok
  obtain ⟨d,eq⟩ := Stored.typed a.property (Site.first hs)
  obtain ⟨f,ef⟩ := Stored.typed b.property (Site.first (Site.rest hs))
  rw [eq,Free] at h
  rw [ef,Free] at new
  let g := if (Properties.Fields.full d).data then {f with getter := none, setter := none}
           else {f with value := none, writable := none}
  have data : Fields g := by
    unfold g
    split
    · exact new.stays rfl
    · intro _ e; cases e
  exact produced (k:="attributes_update") (xs:=[a.val,b.val]) (y:=.attr (g.merge d))
    r109 (by rw [eq,ef]; rfl) (data.merge h)

end JsProof.JSCert.Typed.NoSymbols
