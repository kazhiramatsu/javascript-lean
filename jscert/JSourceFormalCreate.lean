import JSourceMutableSynthesis
import JPreservationLocalCreate
import JPreservationLocalSeed

/-! The formal-parameter rule omits the deletion flag. Its default is a permanent mutable binding. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

theorem Formal.none : (F.None_0 (a:=.t_bool)).val = absent := node_eq r69 rfl

theorem Formal.created (h : Record st.val l d) (key : Name k)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_create_mutable_binding" [l,k,absent]) :
    getKey d k = absent ∧ out.val = normalOut (made st.val l d k false) emptyRV := by
  cases at_spec_env_record_create_mutable_binding run input (quiet rfl) with
  | red_spec_env_record_create_mutable_binding _ _ env name opt b _ recd selected test child =>
    obtain ⟨whereEq,keyEq,optEq⟩ := triple (unwrap r695 input).2
    have flagEq := congrArg Subtype.val selected
    change b.val = op {} "unsome_default" [F.false_0.val,opt.val] at flagEq
    rw [Script.Global.false_bit,optEq,Catch.default_false] at flagEq
    have lookup := Catch.read_env test
    rw [whereEq,h.hit] at lookup
    apply h.create_only key child
    change op {} _ [env.val,name.val,b.val,recd.val] = _
    rw [whereEq,keyEq,flagEq,lookup]
    exact node_eq r696 (Catch.four_ok (h.state.env_clean h.live) key.clean
      (Primitive.clean (.boolean false)) (Catch.decl_clean h.bindings.valid.1))

theorem Formal.create (h : Record st.val l d) (key : Name k)
    (fresh : getKey d k = absent) :
    Response cfg st cx (.node "spec_env_record_create_mutable_binding" [l,k,absent])
      (normalOut (made st.val l d k false) emptyRV) := by
  refine ⟨?_,fun run code => (Formal.created h key run code).2⟩
  let name : E .t_string := ⟨k,key.typed⟩
  let b := Branch.bit false
  refine ⟨F.spec_env_record_create_mutable_binding_3 h.whereAt name F.None_0,
    F.out_void_1 (h.next key false),?_,Catch.void_eq (h.newCell key false).state,
    .red_spec_env_record_create_mutable_binding _ _ _ _ _ b _ _ ?_ h.presence
      (.red_spec_env_record_create_mutable_binding_1_decl_indom _ _ _ _ _ _ _ ?_ ?_)⟩
  · change op {} _ [l,k,(F.None_0 (a:=.t_bool)).val] = _
    rw [Formal.none]
    exact node_eq r695 (three_ok (h.state.env_clean h.live) key.clean
      (Typed.Invariant.Source.clean (.none (a:=.t_bool))))
  · apply Subtype.ext
    change Concrete.flag false = op {} "unsome_default" [F.false_0.val,(F.None_0 (a:=.t_bool)).val]
    rw [Script.Global.false_bit,Formal.none,Catch.default_false]
    rfl
  · exact fun member => (h.contains key).mp member fresh
  · apply Subtype.ext
    change made st.val l d k false = op {} "env_record_write_decl_env"
      [st.val,l,k,op {} "mutability_of_bool" [Concrete.flag false],(F.value_prim_1 F.undef_0).val]
    rw [mode_eq,WithStmt.undef_value]
    exact (h.write_eq key (mode_valid false) (.primitive .undef)).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.none
#print axioms JsProof.JSCert.Source.Formal.created
#print axioms JsProof.JSCert.Source.Formal.create
