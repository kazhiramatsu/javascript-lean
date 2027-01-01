import JPreservationPropertyFresh

/-! Follow the two object-record continuations of
CreateMutableBinding. For eval the configurability argument really
is present and true, and the defining call throws on failure even if
the enclosing script is non-strict. -/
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

open Local (at_spec_env_record_create_mutable_binding at_spec_env_record_create_mutable_binding_1
  at_spec_env_record_create_set_mutable_binding at_spec_env_record_create_set_mutable_binding_1)


theorem Opening.commit (opening : Opening cfg st cx addr key post)
    (state : StateOK st.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_create_mutable_binding_2"
      [l,key.val,yes,addr.val,normalOut st.val no]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_env_record_create_mutable_binding_2 run input
      (quiet_normal rfl state (.value (.primitive (.boolean false)))) with
  | red_spec_env_record_create_mutable_binding_obj_2 _ _ _ _ name mode ptr next updated _ introEq put cont =>
    obtain ⟨_,eqName,eqBit,eqPtr,empty⟩ := Catch.quint (unwrap r697 input).2
    have same : next = st := (Local.tested_bit (b := false) (a := F.false_0) (w := false)
      false_bit empty).1
    subst next
    rw [show ptr = addr from Subtype.ext eqPtr,show name = key from Subtype.ext eqName,
      introEq,show mode = Branch.bit true from Subtype.ext eqBit] at put
    have result : updated = F.out_ter_2 post F.true_0 := opening.defined.mp put
    apply opening_tail opening.state cont
    change op {} "spec_env_record_create_mutable_binding_3" [updated.val] = _
    rw [result,bit_out (b := true) opening.state on]
    exact node_eq r698 (single_ok (on_clean opening.state))

theorem BoundTo.empty (h : BoundTo st l key.val addr provide)
    (opening : Opening cfg st cx addr key post)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_create_mutable_binding_1"
      [l,key.val,yes,envObj addr.val (flag provide)]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_env_record_create_mutable_binding_1 run input (quiet rfl) with
  | red_spec_env_record_create_mutable_binding_1_decl_indom =>
    exact False.elim (object_only (Catch.quad (unwrap r696 input).2).2.2.2)
  | red_spec_env_record_create_mutable_binding_1_object prior _ _ env name mode ptr _ _ probe next =>
    obtain ⟨eqEnv,eqName,eqBit,entry⟩ := Catch.quad (unwrap r696 input).2
    have eqPtr := (pair_args (unwrap r181 entry).2).1
    have miss := opening.missing.force probe (by
      change op {} "spec_object_has_prop" [ptr.val,name.val] = _
      rw [eqName,eqPtr]
      exact node_eq r841 (both_ok h.pointer h.place.name.clean))
    apply opening.commit (l := l) h.place.state next
    change op {} _ [env.val,name.val,mode.val,ptr.val,prior.val] = _
    rw [eqEnv,eqName,eqBit,eqPtr,miss]
    exact node_eq r697 (Catch.five_ok h.place.live_key h.place.name.clean
      (Branch.boolean_clean _) h.pointer
      (Outcome.clean (.terminated h.place.state (.normal (.value (.primitive (.boolean false)))))))

theorem BoundTo.create (h : BoundTo st l key.val addr provide)
    (opening : Opening cfg st cx addr key post) :
    Response cfg st cx (.node "spec_env_record_create_mutable_binding"
      [l,key.val,present yes]) (normalOut post.val emptyRV) := by
  constructor
  · let free := Branch.bit true
    refine ⟨F.spec_env_record_create_mutable_binding_3 h.place.ptr key (F.Some_1 free),
      F.out_void_1 post,?_,Catch.void_eq opening.state,
      .red_spec_env_record_create_mutable_binding _ _ _ _ _ free _ _ ?_ h.test
        (.red_spec_env_record_create_mutable_binding_1_object (F.out_ter_2 st F.false_0)
          _ _ _ _ _ _ _ _ ?_ ?_)⟩
    · change op {} _ [l,key.val,(F.Some_1 (Branch.bit true)).val] = _
      rw [Local.option_eq]
      exact node_eq r695 (three_ok h.place.live_key h.place.name.clean (Local.option_clean true))
    · apply Subtype.ext
      change yes = op {} "unsome_default" [F.false_0.val,(F.Some_1 (Branch.bit true)).val]
      rw [false_bit,Local.option_eq,Local.assigned]
      rfl
    · exact (opening.missing.iff (node_eq r841 (both_ok h.pointer h.place.name.clean))).mpr
        (bit_out (b := false) h.place.state false_bit)
    · exact .red_spec_env_record_create_mutable_binding_obj_2 install st cx _ _ _ _ st _ _ rfl
        (opening.defined.mpr rfl)
        (.red_spec_env_record_create_mutable_binding_obj_3 st post cx
          (F.resvalue_value_1 (F.value_prim_1 (F.prim_bool_1 F.true_0))))
  · intro term o run input
    cases at_spec_env_record_create_mutable_binding run input (quiet rfl) with
    | red_spec_env_record_create_mutable_binding _ _ env name opt bit _ entry selected test child =>
      obtain ⟨eqEnv,eqName,eqOpt⟩ := triple (unwrap r695 input).2
      have eqBit := congrArg Subtype.val selected
      change bit.val = op {} "unsome_default" [F.false_0.val,opt.val] at eqBit
      rw [false_bit,eqOpt,show yes = flag true from rfl,Local.assigned] at eqBit
      apply h.empty opening child
      change op {} _ [env.val,name.val,bit.val,entry.val] = _
      rw [eqEnv,eqName,eqBit,h.chosen eqEnv test]
      exact node_eq r696 (Catch.four_ok h.place.live_key h.place.name.clean
        (Branch.boolean_clean _) h.record_ok)

end JsProof.JSCert.Typed.Invariant.Property
