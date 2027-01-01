import JPreservationPropertyHas
import JPreservationLocalSearch

/-!
An object-backed environment is identified by its actual entry in the
state, not by an identifier-spelling convention. The object and its
provide-this flag survive plain data-property edits. This also covers
the initial object environment at globalEnv.
-/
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


structure BoundTo (st : St) (l k : T) (addr : E .t_object_loc) (provide : Bool) : Prop where
  place : Place st.val l k
  pointer : addr.val.ok = true
  record : getKey (st.val.atN 1) l = envObj addr.val (flag provide)

theorem BoundTo.after (h : BoundTo st l k addr provide)
    (f : Frame st post addr word) : BoundTo post l k addr provide :=
  ⟨h.place.later f.state f.later,h.pointer,by rw [f.env,h.record]⟩

theorem root_binding (state : StateOK st.val) (name : Name k) :
    BoundTo st globalEnv k (Script.Global.addressOf 21) false := by
  have live : Bound (st.val.atN 1) globalEnv := by
    by_cases yes : Bound (st.val.atN 1) globalEnv
    · exact yes
    · have test := state.global
      rw [getKey_missing yes] at test
      exact False.elim ((by decide : ("None" : String) ≠ "env_record_object") (T.node.inj test).1)
  exact ⟨⟨state,live,name⟩,by simp [Script.Global.addressOf,loc,T.ok],state.global⟩

theorem BoundTo.record_ok (h : BoundTo st l k addr provide) :
    (envObj addr.val (flag provide)).ok = true := by
  simp [envObj,T.ok,h.pointer,Branch.boolean_clean]

theorem BoundTo.test (h : BoundTo st l k addr provide) :
    holds (F.env_record_binds_3 st h.place.ptr (F.env_record_object_2 addr (Branch.bit provide))) := by
  change op {} "env_record_binds" [st.val,l,op {} "env_record_object" [addr.val,flag provide]] = yes
  rw [node_eq r181 (both_ok h.pointer (Branch.boolean_clean _))]
  exact Catch.reads_env h.place.state h.place.live_key h.record_ok h.record

theorem BoundTo.chosen (h : BoundTo st l k addr provide) {env : E .t_env_loc}
    {entry : E .t_env_record} (eq : env.val = l) (test : holds (F.env_record_binds_3 st env entry)) :
    entry.val = envObj addr.val (flag provide) := by
  have hit := Catch.read_env test
  rw [eq,h.record] at hit
  exact hit

theorem object_only (hit : op {} "env_record_decl" [x] = envObj y z) : False :=
  (by decide : ("env_record_decl" : String) ≠ "env_record_object") (unwrap r180 hit).1

theorem BoundTo.check (h : BoundTo st l k addr provide)
    (probe : Response cfg st cx (.node "spec_object_has_prop" [addr.val,k])
      (normalOut st.val (flag bit)))
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_env_record_has_binding_1"
      [l,k,envObj addr.val (flag provide)]) :
    out.val = normalOut st.val (flag bit) := by
  cases at_spec_env_record_has_binding_1 run code (quiet rfl) with
  | red_spec_env_record_has_binding_1_decl =>
    exact False.elim (object_only (triple (unwrap r707 code).2).2.2)
  | red_spec_env_record_has_binding_1_object _ _ _ name ptr _ _ child =>
    obtain ⟨_,eqName,eqRecord⟩ := triple (unwrap r707 code).2
    apply probe.force child
    change op {} "spec_object_has_prop" [ptr.val,name.val] = _
    rw [(pair_args (unwrap r181 eqRecord).2).1,eqName]
    exact node_eq r841 (both_ok h.pointer h.place.name.clean)

theorem BoundTo.ask (h : BoundTo st l k addr provide)
    (probe : Response cfg st cx (.node "spec_object_has_prop" [addr.val,k])
      (normalOut st.val (flag bit))) :
    Asked cfg st cx l k bit := by
  constructor
  · let observed := F.out_ter_2 st (Branch.bit bit)
    have eq : observed.val = normalOut st.val (flag bit) := bit_out h.place.state rfl
    refine ⟨F.spec_env_record_has_binding_2 h.place.ptr h.place.key,observed,
      node_eq r706 (both_ok h.place.live_key h.place.name.clean),eq,
      .red_spec_env_record_has_binding _ _ _ _ _ _ h.test ?_⟩
    refine .red_spec_env_record_has_binding_1_object _ _ _ _ _ _ _ ?_
    exact (probe.iff (node_eq r841 (both_ok h.pointer h.place.name.clean))).mpr eq
  · intro term o run code
    cases at_spec_env_record_has_binding run code (quiet rfl) with
    | red_spec_env_record_has_binding _ _ env name _ r test child =>
      obtain ⟨eqEnv,eqName⟩ := pair_args (unwrap r706 code).2
      apply h.check probe child
      change op {} "spec_env_record_has_binding_1" [env.val,name.val,r.val] = _
      rw [eqEnv,eqName,h.chosen eqEnv test]
      exact node_eq r707 (three_ok h.place.live_key h.place.name.clean h.record_ok)

end JsProof.JSCert.Typed.Invariant.Property
