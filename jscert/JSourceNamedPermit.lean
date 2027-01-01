import JSourceNamedRead

/-! Derive the permission checks in the heap containing the global
    identifier. The own lookup, prototype lookup and extensibility
    checks all use that same live state. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

variable {p : StringAccess} {o : Objects.Object} {out : E .t_out}
  {cx : E .t_execution_ctx}
open Typed.Invariant.Script.Global hiding Key


def Named.Free (p : StringAccess) (o : Objects.Object) :=
  Objects.StringIndex.own p.job.text o (.string p.job.word) = none ∧ p.job.word ≠ Restore.decimalUnits

theorem Named.Box.blank (h : Named.Box p st name c o) (free : Named.Free p o)
    (r : Getter) :
    FreshDefine.original cfg st cx p.job.ptr p.job.key r ↔ r = DataGet.missing st := by
  have seen := StringDefine.original_answer free.1 free.2
  constructor
  · intro run
    obtain ⟨_,hit,reply⟩ := UniqueGet.forced h.layout p.job.name run
      (node_eq r832 (both_ok h.layout.ready.pointer (text_clean _)))
    cases Option.some.inj (hit.symm.trans seen)
    exact Subtype.ext (reply.trans (DataGet.empty h.root.table.state.clean).2.symm)
  · rintro rfl
    obtain ⟨k,out,name,_,proof,got⟩ := UniqueGet.table h.layout p.job.name seen cfg cx
    have same : k = p.job.key := Subtype.ext name
    have absent : out = DataGet.missing st :=
      Subtype.ext (got.trans (DataGet.empty h.root.table.state.clean).2.symm)
    subst out k
    exact proof

theorem Named.Box.prototype_slot (h : Named.Box p st name c o) :
    holds (F.object_proto_3 st p.job.ptr (F.value_object_1 (addressOf 70))) := by
  have parent : slot (getObj st.val p.job.ptr.val) "object_proto_" = loc 70 := by
    rw [h.layout.ready.found]
    change (o.prototype.map loc).getD nullV = _
    rw [h.parent]
    rfl
  have value : (F.value_object_1 (addressOf 70)).val = loc 70 :=
    ptr_node (x:=loc 70) (by simp [loc,T.ok])
  exact (proto _ _ _).mpr ⟨three_ok h.root.table.state.clean h.layout.ready.pointer
    (by rw [value]; simp [loc,T.ok]),value.trans parent.symm⟩

theorem Named.Box.parent_lookup (h : Named.Box p st name c o) :
    Execution.Derives cfg (.spec st cx
      (F.spec_object_get_prop_2_3 p.job.ptr p.job.key (DataGet.missing st)) (DataGet.missing st)) :=
  .red_spec_object_get_prop_2_undef st st cx p.job.ptr p.job.key (F.value_object_1 (addressOf 70)) _
    h.prototype_slot (.red_spec_object_get_prop_3_not_null st cx p.job.ptr p.job.key (addressOf 70) _
      (lookup_exists cfg cx h.root.table.state h.chain rfl rfl))

theorem Named.Box.can_create (h : Named.Box p st name c o) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_can_put_2_3 p.job.ptr p.job.key (DataGet.missing st)) (F.out_ter_2 st F.true_0)) := by
  refine .red_spec_object_can_put_2_undef st st cx p.job.ptr p.job.key _ (F.value_object_1 (addressOf 70))
    h.prototype_slot (.red_spec_object_can_put_4_not_null st cx p.job.ptr p.job.key (addressOf 70) _
      _ (lookup_exists cfg cx h.root.table.state h.chain rfl rfl) ?_)
  change Execution.Derives cfg (.expr st cx
    (F.spec_object_can_put_5_2 p.job.ptr (DataGet.missing st)) _)
  rw [←(DataGet.empty h.root.table.state.clean).1]
  exact .red_spec_object_can_put_5_undef st st cx p.job.ptr F.true_0
      (h.layout.ready.extensible h.openObj)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.Box.blank
#print axioms JsProof.JSCert.Source.Named.Box.prototype_slot
#print axioms JsProof.JSCert.Source.Named.Box.parent_lookup
#print axioms JsProof.JSCert.Source.Named.Box.can_create
