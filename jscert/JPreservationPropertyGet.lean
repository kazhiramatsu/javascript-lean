import JPreservationPropertyObject

/-! On a present binding, GetBindingValue first checks HasProperty and
then calls [[Get]] on the original object in the resulting state. -/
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

open Local (at_spec_env_record_get_binding_value at_spec_env_record_get_binding_value_1)

theorem BoundTo.fetch (h : BoundTo st l k addr provide)
    (get : Response cfg st cx (.node "spec_object_get" [addr.val,k]) t)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_env_record_get_binding_value_2"
      [k,flag strict,addr.val,normalOut st.val yes]) :
    out.val = t := by
  cases at_spec_env_record_get_binding_value_2 run code
      (quiet_normal rfl h.place.state (on_normal _)) with
  | red_spec_env_record_get_binding_value_obj_2_false _ _ _ _ _ next =>
    exact False.elim (off_rejected (st := next) (Catch.quad (unwrap r705 code).2).2.2.2)
  | red_spec_env_record_get_binding_value_obj_2_true _ _ name _ ptr next _ child =>
    obtain ⟨eqName,_,eqPtr,hit⟩ := Catch.quad (unwrap r705 code).2
    have same : next = st := Subtype.ext (on_read (st := next) (a := F.true_0) hit)
    subst next
    apply get.force child
    change op {} "spec_object_get" [ptr.val,name.val] = _
    rw [eqName,eqPtr]
    exact node_eq r828 (both_ok h.pointer h.place.name.clean)

theorem BoundTo.read_branch (h : BoundTo st l k addr provide)
    (probe : Response cfg st cx (.node "spec_object_has_prop" [addr.val,k])
      (normalOut st.val yes))
    (get : Response cfg st cx (.node "spec_object_get" [addr.val,k]) t)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_env_record_get_binding_value_1"
      [l,k,flag strict,envObj addr.val (flag provide)]) :
    out.val = t := by
  cases at_spec_env_record_get_binding_value_1 run code (quiet rfl) with
  | red_spec_env_record_get_binding_value_1_decl_uninitialized =>
    exact False.elim (object_only (Catch.quad (unwrap r704 code).2).2.2.2)
  | red_spec_env_record_get_binding_value_1_decl_initialized =>
    exact False.elim (object_only (Catch.quad (unwrap r704 code).2).2.2.2)
  | red_spec_env_record_get_binding_value_1_object prior _ _ _ name mode ptr _ _ test child =>
    obtain ⟨_,eqName,eqBit,entry⟩ := Catch.quad (unwrap r704 code).2
    have eqPtr := (pair_args (unwrap r181 entry).2).1
    have hit := probe.force test (by
      change op {} "spec_object_has_prop" [ptr.val,name.val] = _
      rw [eqPtr,eqName]
      exact node_eq r841 (both_ok h.pointer h.place.name.clean))
    apply h.fetch (strict := strict) get child
    change op {} "spec_env_record_get_binding_value_2" [name.val,mode.val,ptr.val,prior.val] = _
    rw [eqName,eqBit,eqPtr,hit]
    exact node_eq r705 (Catch.four_ok h.place.name.clean (Branch.boolean_clean _)
      h.pointer (on_clean h.place.state))

theorem BoundTo.read (h : BoundTo st l k addr provide)
    (probe : Response cfg st cx (.node "spec_object_has_prop" [addr.val,k])
      (normalOut st.val yes))
    (get : Response cfg st cx (.node "spec_object_get" [addr.val,k]) t) (strict : Bool) :
    Response cfg st cx (.node "spec_env_record_get_binding_value" [l,k,flag strict]) t := by
  constructor
  · obtain ⟨_,o,_,eq,_⟩ := get.existsRun
    refine ⟨F.spec_env_record_get_binding_value_3 h.place.ptr h.place.key (Branch.bit strict),o,
      node_eq r703 (three_ok h.place.live_key h.place.name.clean (Branch.boolean_clean _)),eq,
      .red_spec_env_record_get_binding_value _ _ _ _ _ _ _ h.test ?_⟩
    refine .red_spec_env_record_get_binding_value_1_object (F.out_ter_2 st F.true_0)
      st cx h.place.ptr h.place.key (Branch.bit strict) addr (Branch.bit provide) o ?_ ?_
    · exact (probe.iff (node_eq r841 (both_ok h.pointer h.place.name.clean))).mpr
        (bit_out (b := true) h.place.state on)
    · refine .red_spec_env_record_get_binding_value_obj_2_true st cx _ _ _ st o ?_
      exact (get.iff (node_eq r828 (both_ok h.pointer h.place.name.clean))).mpr eq
  · intro term o run code
    cases at_spec_env_record_get_binding_value run code (quiet rfl) with
    | red_spec_env_record_get_binding_value entry _ _ env name mode _ test child =>
      obtain ⟨eqEnv,eqName,eqBit⟩ := triple (unwrap r703 code).2
      apply h.read_branch (strict := strict) probe get child
      change op {} "spec_env_record_get_binding_value_1" [env.val,name.val,mode.val,entry.val] = _
      rw [eqEnv,eqName,eqBit,h.chosen eqEnv test]
      exact node_eq r704 (Catch.four_ok h.place.live_key h.place.name.clean
        (Branch.boolean_clean _) h.record_ok)

theorem BoundTo.read_data (h : BoundTo st l key.val addr provide)
    (p : Present st addr key (.data base w enum conf)) (slots : Readable st addr)
    (valid : Value st.val (.val base)) (strict : Bool) :
    Query cfg st cx .t_value
      (.node "spec_get_value" [Local.reference l key.val strict]) (answer st.val (.val base)) :=
  h.place.get h.place.state valid (h.read (p.has slots) (p.get slots) strict)

end JsProof.JSCert.Typed.Invariant.Property
