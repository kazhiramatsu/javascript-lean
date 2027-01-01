import JSourceGetObservation

/-! A miss returns undefined only when the prototype really is null.
    These lemmas serve the null-prototype projection used for
    StringReplay. They do not apply to every missing key on a String. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Objects Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}

def DataGet.missing (st : E .t_state) := F.ret_2 st F.full_descriptor_undef_0

theorem DataGet.edge (ready : HeapReplay.Ready st l o c m) (last : o.prototype = none) :
    holds (F.object_proto_3 st l (F.value_prim_1 F.null_0)) := by
  have null : (F.value_prim_1 F.null_0).val = nullV := by
    change op {} "value_prim" [op {} "null" []] = _
    rw [compute_eq (xs:=[]) (v:=nullV) r322 rfl rfl]
    exact compute_eq r1016 (single_ok (by simp [nullV,T.ok])) rfl
  change op {} "object_proto" [st.val,l.val,(F.value_prim_1 F.null_0).val] = yes
  rw [null,Typed.Invariant.Script.Global.proto,ready.found]
  refine ⟨by simp [ready.state,ready.pointer,nullV,T.ok],?_⟩
  change nullV = (o.prototype.map loc).getD nullV
  rw [last]
  rfl

theorem DataGet.empty (safe : st.val.ok = true) :
    F.dret_2 st F.full_descriptor_undef_0 = DataGet.missing st ∧
    (DataGet.missing st).val = answer st.val (Restore.readDescriptor none) := by
  let miss := atom "full_descriptor_undef"
  have good : miss.ok = true := by simp [miss,atom,T.ok]
  have plain : (DataGet.missing st).val = answer st.val (Restore.readDescriptor none) := by
    change op {} "ret" [st.val,op {} "full_descriptor_undef" []] = _
    rw [node_eq (xs:=[]) r288 rfl]
    exact compute_eq r486 (both_ok safe good) rfl
  refine ⟨Subtype.ext ?_,plain⟩
  change op {} "dret" [st.val,op {} "full_descriptor_undef" []] = _
  rw [plain,node_eq (xs:=[]) r288 rfl]
  exact compute_eq r175 (both_ok safe good) rfl

theorem DataGet.undefined (safe : st.val.ok = true) :
    (F.out_ter_2 st (F.res_normal_1 (F.resvalue_value_1
      (F.value_prim_1 F.undef_0)))).val = normalOut st.val Concrete.undef := by
  change op {} "out_ter" [st.val,op {} "res_normal" [op {} "resvalue_value"
    [op {} "value_prim" [op {} "undef" []]]]] = _
  have val : Concrete.undef.ok = true := by simp [Concrete.undef,T.ok]
  rw [compute_eq (v:=Concrete.undef) (xs:=[]) r1012 rfl rfl,
    compute_eq (v:=Concrete.undef) r1016 (single_ok val) rfl,
    compute_eq (v:=Concrete.undef) r485 (single_ok val) rfl,
    compute_eq (v:=Concrete.result "normal" Concrete.undef) r472 (single_ok val) rfl]
  exact compute_eq r379 (both_ok safe
    (by simp [Concrete.result,atom,emptyLab,T.ok,Concrete.asVal,Concrete.undef])) rfl

theorem DataGet.absent (methods : DataGet.Methods st l)
    (last : holds (F.object_proto_3 st l (F.value_prim_1 F.null_0)))
    (own : StringReplay.LookupAt st l word none)
    (cfg : Input) (cx : E .t_execution_ctx) :
    DataGet.Read cfg st cx l word none .undef := by
  obtain ⟨key,r,name,raw,checked,eq⟩ := own cfg cx
  have plain := (DataGet.empty methods.clean).1
  have same : r = DataGet.missing st :=
    Subtype.ext (eq.trans (DataGet.empty methods.clean).2.symm)
  subst r
  have follow : DataGet.Both cfg (.spec st cx
      (F.spec_object_get_prop_3_3 l key F.null_0) (DataGet.missing st)) := by
    rw [← plain]
    exact ⟨.red_spec_object_get_prop_3_null st cx l key,
      .red_spec_object_get_prop_3_null st cx l key⟩
  have property : DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2 l key)
      (DataGet.missing st)) := by
    constructor
    · refine .red_spec_object_get_prop st cx l key _ _ methods.property ?_
      exact .red_spec_object_get_prop_1_default st cx l key _ _ raw
        (.red_spec_object_get_prop_2_undef st st cx l key _ _ last follow.reference)
    · refine .red_spec_object_get_prop st cx l key _ _ methods.property ?_
      exact .red_spec_object_get_prop_1_default st cx l key _ _ checked
        (.red_spec_object_get_prop_2_undef st st cx l key _ _ last follow.execution)
  let result := F.out_ter_2 st (F.res_normal_1 (F.resvalue_value_1 (F.value_prim_1 F.undef_0)))
  have tail : DataGet.Both cfg (.expr st cx
      (F.spec_object_get_2_2 l (DataGet.missing st)) result) := by
    rw [← plain]
    exact ⟨.red_spec_object_get_2_undef st st cx _,.red_spec_object_get_2_undef st st cx _⟩
  refine ⟨key,DataGet.missing st,result,name,⟨raw,checked⟩,property,?_,eq,
    DataGet.undefined methods.clean⟩
  constructor
  · refine .red_spec_object_get st cx l key _ _ methods.get ?_
    exact .red_spec_object_get_1_default st cx _ l key _ _ property.reference tail.reference
  · refine .red_spec_object_get st cx l key _ _ methods.get ?_
    exact .red_spec_object_get_1_default st cx _ l key _ _ property.execution tail.execution

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.DataGet.edge
#print axioms JsProof.JSCert.Source.DataGet.empty
#print axioms JsProof.JSCert.Source.DataGet.undefined
#print axioms JsProof.JSCert.Source.DataGet.absent
