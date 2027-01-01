import JSourceFieldsOnly
import JSourceFieldsRules

/-! The descriptor guard used by the execution step is sufficient for
the ordinary object update to be an identity, including the order of
property keys. The precondition refers to the actual object at the
location supplied by the caller. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total

theorem Field.absence {α : Type} [BEq α] [LawfulBEq α] (x : Option α) :
    Concrete.covers none x = true ↔ x = none := by
  cases x <;> simp [Concrete.covers]

theorem Field.merge_unchanged (a : Descriptor) (d : Fields)
    (covered : Field.contains (Fields.full a) d = true) :
    d.valid = true ∧ d.merge a = a := by
  cases a with
  | data x w e c =>
    simp only [Fields.full, Field.contains, Bool.and_eq_true, Field.covers_getD, Field.absence] at covered
    obtain ⟨⟨⟨⟨⟨v,b⟩,g⟩,s⟩,fe⟩,fc⟩ := covered
    have absent : d.accessor = false := by simp [Fields.accessor,g,s]
    simp only [Fields.valid,absent,Bool.and_false,Bool.not_false,Fields.merge,
      Descriptor.configurable,Descriptor.enumerable,Bool.false_eq_true,ite_false,← v,← b,← fe,← fc,and_self]
  | accessor get set e c =>
    simp only [Fields.full, Field.contains, Bool.and_eq_true, Field.covers_getD, Field.absence] at covered
    obtain ⟨⟨⟨⟨⟨v,b⟩,g⟩,s⟩,fe⟩,fc⟩ := covered
    have absent : d.data = false := by simp [Fields.data,v,b]
    simp only [Fields.valid,absent,Bool.false_and,Bool.not_false,Fields.merge,
      Descriptor.configurable,Descriptor.enumerable,Bool.false_eq_true,ite_false,← g,← s,← fe,← fc,and_self]

theorem Field.redefine {o : Object} {k : Key} {old : Descriptor} {d : Fields}
    (found : o.own k = some old) (covered : Field.contains (Fields.full old) d = true) :
    define o k d = some o := by
  have eq := Field.merge_unchanged old d covered
  have unchanged := redefine_empty found
  rw [update_iff found,eq.2]
  rw [update_iff found,empty_merge] at unchanged
  exact ⟨eq.1,unchanged.2⟩

theorem Field.some_attr (old : Descriptor) :
    (F.Some_1 (Field.attr old)).val = present (.attr old) := by
  change op {} "Some" [(Field.attr old).val] = _
  rw [Field.attr_val]
  exact (Site.node_iff (xs := [.attr old]) r70 _ _).mpr ⟨rfl,rfl,by simp [T.ok]⟩

set_option backward.match.sparseCases true in
theorem Field.property {s : E .t_state} {l : E .t_object_loc} {k : E .t_string}
    {key : List Nat} {o : Object} {old : Descriptor}
    (hs : s.val.ok = true) (hl : l.val.ok = true) (hk : k.val = units key)
    (lookup : (getObj s.val l.val).atN 0 = .obj o) (found : o.own (.string key) = some old) :
    holds (F.object_property_4 s l k (F.Some_1 (Field.attr old))) := by
  change op {} "object_property" [s.val,l.val,k.val,(F.Some_1 (Field.attr old)).val] = _
  rw [hk, Field.some_attr, routedCompute {}
    [s.val,l.val,units key,present (.attr old)] r356 (by simp [hs,hl,units,present,T.ok])]
  have prop : heapOps "object_property" [s.val,l.val,units key,present (.attr old)] = some yes := by
    change (match (getObj s.val l.val).atN 0 with
      | .obj x => some (flag (opt T.attr (x.own (.string key)) == present (.attr old)))
      | _ => some no) = some yes
    rw [lookup]
    change some (flag (opt T.attr (o.own (.string key)) == present (.attr old))) = some yes
    rw [found,Option.some.injEq, yes,Bits.flag_eq,T.beq_iff]
    rfl
  rw [compute,prop]
  rfl

/-- At the same state and string key, get a real property guard,
an identity ordinary update, and the only possible outcome of the
continuation, with no assumptions on the derivation tree. -/
theorem Field.observe (cfg : Input) (c : E .t_execution_ctx)
    {s : E .t_state} {l : E .t_object_loc} {k : E .t_string} {fail ext : E .t_bool}
    {key : List Nat} {o : Object} {old : Descriptor} {d : Fields}
    (hs : s.val.ok = true) (hl : l.val.ok = true) (hk : k.val = units key)
    (hb : fail.val.ok = true) (he : ext.val.ok = true)
    (lookup : (getObj s.val l.val).atN 0 = .obj o) (found : o.own (.string key) = some old)
    (covered : Field.contains (Fields.full old) d = true) :
    holds (F.object_property_4 s l k (F.Some_1 (Field.attr old))) ∧
    define o (.string key) d = some o ∧
    ∀ out, Execution.Derives cfg (.expr s c (Field.request l k old d fail ext) out) ↔
      out = F.out_ter_2 s F.true_0 := by
  refine ⟨Field.property hs hl hk lookup found, Field.redefine found covered, fun out =>
    Field.all_outcomes s c hl ?_ hb he covered out⟩
  rw [hk]
  simp [units,T.ok]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Field.absence
#print axioms JsProof.JSCert.Source.Field.merge_unchanged
#print axioms JsProof.JSCert.Source.Field.redefine
#print axioms JsProof.JSCert.Source.Field.some_attr
#print axioms JsProof.JSCert.Source.Field.property
#print axioms JsProof.JSCert.Source.Field.observe
