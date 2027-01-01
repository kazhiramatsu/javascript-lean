import JSourceFieldsRun
import JSitePattern
import JSiteDispatch

/-! Identify the unchanged-property case using the actual operation
name, the order of the six operands and the full descriptor. No predicted
outcome or subproof is part of this predicate. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Routing

def Field.Included (q : T) : Prop :=
  ∃ l k d fail old ext, q = .node "spec_object_define_own_prop_3"
    [l,k,.fields d,fail,.attr old,ext] ∧ Field.contains (Fields.full old) d = true

theorem Field.full_value (old : Descriptor) :
    (F.full_descriptor_some_1 (Field.attr old)).val = T.attr old := by
  change op {} "full_descriptor_some" [(Field.attr old).val] = _
  rw [Field.attr_val, routedCompute {} [T.attr old] Total.r287 (by simp [T.ok])]
  rfl

theorem Field.hit {l : E .t_object_loc} {k : E .t_string} {old : Descriptor} {d : Fields}
    {fail ext : E .t_bool} (hl : l.val.ok = true) (hk : k.val.ok = true)
    (hb : fail.val.ok = true) (he : ext.val.ok = true)
    (covered : Field.contains (Fields.full old) d = true) :
    Field.Included (Field.request l k old d fail ext).val := by
  refine ⟨l.val,k.val,d,fail.val,old,ext.val,?_,covered⟩
  change op {} "spec_object_define_own_prop_3"
    [l.val,k.val,.fields d,fail.val,(F.full_descriptor_some_1 (Field.attr old)).val,ext.val] = _
  rw [Field.full_value]
  exact (Site.node_iff (xs := [l.val,k.val,.fields d,fail.val,.attr old,ext.val]) r791 _ _).mpr
    ⟨rfl,rfl,by simp only [List.all_cons,List.all_nil,hl,hk,hb,he,T.ok]; rfl⟩

theorem Field.project {l k d b a ext : T}
    (p : Field.Included (op {} "spec_object_define_own_prop_3" [l,k,d,b,a,ext])) :
    ∃ desc old, d = .fields desc ∧ a = .attr old ∧ Field.contains (Fields.full old) desc = true := by
  obtain ⟨_,_,desc,_,old,_,code,inc⟩ := p
  have eq := ((Site.node_iff (xs := [l,k,d,b,a,ext]) r791 _ _).mp code).2.1
  simp only [List.cons.injEq] at eq
  exact ⟨desc,old,eq.2.2.1,eq.2.2.2.2.1,inc⟩

theorem Field.raw_value {v : E .t_attributes} {old : Descriptor}
    (eq : (F.full_descriptor_some_1 v).val = T.attr old) : v = Field.attr old := by
  change op {} "full_descriptor_some" [v.val] = .attr old at eq
  have ok := Site.inputs "full_descriptor_some" [v.val] (by rw [eq]; simp [T.ok])
  rw [routedCompute {} [v.val] r287 ok] at eq
  apply Subtype.ext
  rw [Field.attr_val]
  exact eq

theorem Field.must_include {l k} {a : E .t_attributes} {d : E .t_descriptor} {b ext}
    (p : Field.Included (F.spec_object_define_own_prop_3_6
      l k d b (F.full_descriptor_some_1 a) ext).val) :
    holds (F.descriptor_contains_2 a d) := by
  obtain ⟨desc,old,eqd,eqa,inc⟩ := Field.project (l := l.val) (k := k.val)
    (d := d.val) (b := b.val) (a := (F.full_descriptor_some_1 a).val) (ext := ext.val) p
  have da : d = Field.desc desc := Subtype.ext eqd
  rw [Field.raw_value eqa, da]
  exact (Field.includes_iff _ _).mpr inc

theorem Field.not_missing {l k d b ext} (p : Field.Included
    (F.spec_object_define_own_prop_3_6 l k d b F.full_descriptor_undef_0 ext).val) :
    False := by
  obtain ⟨_,_,_,eq,_⟩ := Field.project (l := l.val) (k := k.val)
    (d := d.val) (b := b.val) (a := F.full_descriptor_undef_0.val) (ext := ext.val) p
  change op {} "full_descriptor_undef" [] = _ at eq
  rw [routedAtom {} r288] at eq
  cases eq

theorem Field.candidates : Routing.candidates "spec_object_define_own_prop_3" = [14] :=
  by decide +kernel

theorem Field.dispatch {g : Judgment} {xs} {cfg : Input} (act : Execution.Applies cfg g xs)
    (p : Field.Included (payload g)) : Execution.Family14 cfg g xs := by
  obtain ⟨l,k,d,b,old,ext,eq,_⟩ := p
  refine execution_only (i:=14) act ?_ ?_ ?_
  · rw [eq]; exact (by decide : ("spec_object_define_own_prop_3" : String) ≠ "")
  · rw [eq]
    rintro ⟨_,none,_⟩
    change absent = present _ at none
    exact (by decide : ("None" : String) ≠ "Some") (T.node.inj none).1
  · rw [eq]; exact Field.candidates

theorem Field.foreign {k : String} {xs : List T}
    (rt : route k xs.length = some (k,xs.length,"node"))
    (ne : k ≠ "spec_object_define_own_prop_3") (included : Field.Included (op {} k xs)) :
    False := by
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := included
  exact ne ((Site.node_iff rt _ _).mp eq).1

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Field.full_value
#print axioms JsProof.JSCert.Source.Field.hit
#print axioms JsProof.JSCert.Source.Field.project
#print axioms JsProof.JSCert.Source.Field.raw_value
#print axioms JsProof.JSCert.Source.Field.must_include
#print axioms JsProof.JSCert.Source.Field.not_missing
#print axioms JsProof.JSCert.Source.Field.candidates
#print axioms JsProof.JSCert.Source.Field.dispatch
#print axioms JsProof.JSCert.Source.Field.foreign
