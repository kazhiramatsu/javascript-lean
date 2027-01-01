import JPreservationPropertyGet

/-! Assignment through an object environment does not touch the
environment table. Propagate the [[Put]] outcome even if it is an
abrupt completion, rather than replacing it with a void result. -/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)

open Script.Global (at_spec_env_record_has_binding at_spec_env_record_has_binding_1)
open Local (Place Asked)
variable {provide bit : Bool}

open Local (at_spec_env_record_set_mutable_binding at_spec_env_record_set_mutable_binding_1)

theorem BoundTo.set_branch (h : BoundTo st l k addr provide)
    (value : Value st.val x)
    (put : Response cfg st cx (.node "spec_object_put" [addr.val,k,x,flag strict]) t)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_set_mutable_binding_1"
      [l,k,x,flag strict,envObj addr.val (flag provide)]) :
    out.val = t := by
  cases at_spec_env_record_set_mutable_binding_1 run input (quiet rfl) with
  | red_spec_env_record_set_mutable_binding_1_decl_mutable =>
    exact False.elim (object_only (Catch.quint (unwrap r712 input).2).2.2.2.2)
  | red_spec_env_record_set_mutable_binding_1_decl_non_mutable =>
    exact False.elim (object_only (Catch.quint (unwrap r712 input).2).2.2.2.2)
  | red_spec_env_record_set_mutable_binding_1_object _ _ _ name item mode ptr _ _ call =>
    obtain ⟨_,eqName,eqValue,eqBit,entry⟩ := Catch.quint (unwrap r712 input).2
    apply put.force call
    change op {} "spec_object_put" [ptr.val,name.val,item.val,mode.val] = _
    rw [(pair_args (unwrap r181 entry).2).1,eqName,eqValue,eqBit]
    exact node_eq r844 (Catch.four_ok h.pointer h.place.name.clean value.clean
      (Branch.boolean_clean _))

theorem BoundTo.set (h : BoundTo st l k addr provide)
    (value : Value st.val x)
    (put : Response cfg st cx (.node "spec_object_put" [addr.val,k,x,flag strict]) t) :
    Response cfg st cx (.node "spec_env_record_set_mutable_binding" [l,k,x,flag strict]) t := by
  constructor
  · let arg : E .t_value := ⟨x,value.typed⟩
    obtain ⟨_,o,_,eq,_⟩ := put.existsRun
    refine ⟨F.spec_env_record_set_mutable_binding_4 h.place.ptr h.place.key arg (Branch.bit strict),
      o,node_eq r711 (Catch.four_ok h.place.live_key h.place.name.clean value.clean
        (Branch.boolean_clean _)),eq,.red_spec_env_record_set_mutable_binding _ _ _ _ _ _ _ _ h.test
        (.red_spec_env_record_set_mutable_binding_1_object _ _ _ _ _ _ _ _ _ ?_)⟩
    exact (put.iff (node_eq r844 (Catch.four_ok h.pointer h.place.name.clean value.clean
      (Branch.boolean_clean _)))).mpr eq
  · intro term o run input
    cases at_spec_env_record_set_mutable_binding run input (quiet rfl) with
    | red_spec_env_record_set_mutable_binding _ _ env name data mode _ entry test child =>
      obtain ⟨eqEnv,eqName,eqVal,eqBit⟩ := Catch.quad (unwrap r711 input).2
      apply h.set_branch value put child
      change op {} _ [env.val,name.val,data.val,mode.val,entry.val] = _
      rw [eqEnv,eqName,eqVal,eqBit,h.chosen eqEnv test]
      exact node_eq r712 (Catch.five_ok h.place.live_key h.place.name.clean value.clean
        (Branch.boolean_clean _) h.record_ok)

theorem BoundTo.put_value (h : BoundTo st l k addr provide)
    (value : Value st.val x)
    (put : Response cfg st cx (.node "spec_object_put" [addr.val,k,x,flag strict]) t) :
    Response cfg st cx (.node "spec_put_value" [Local.reference l k strict,x]) t :=
  h.place.put value (h.set value put)

theorem BoundTo.write_data (h : BoundTo st l (units word) addr provide)
    (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (ordinary : Ordinary obj c m)
    (found : obj.own (.string word) = some (.data base true enum conf))
    (strict : Bool) (value : Value st.val (.val item)) :
    Response cfg st cx
      (.node "spec_put_value" [Local.reference l (units word) strict,.val item])
      (normalOut (edited heap valid base item enum conf).val emptyRV) :=
  h.put_value value (ordinary.observe (val := ⟨_,value.typed⟩) (b := Branch.bit strict)
    heap valid h.place.state found (Branch.boolean_clean _) rfl value)

end JsProof.JSCert.Typed.Invariant.Property
