import JSourceImmutableCreate

/-! Initialization requires the uninitialized marker. Its one legal output is a record with the immutable marker. -/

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

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)

theorem Immutable.force (h : Record st.val l d) (key : Name k)
    (live : Typed.Invariant.Value st.val x)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_env_record_initialize_immutable_binding" [l,k,x]) :
    (∃ old, getKey d k = pair Immutable.waiting old) ∧
      out.val = normalOut (Immutable.frozen h key live).val emptyRV := by
  cases at_spec_env_record_initialize_immutable_binding run code (quiet rfl) with
  | red_spec_env_record_initialize_immutable_binding recd old _ _ ptr nm val finish test marker write =>
    obtain ⟨addr,name,input⟩ := triple (unwrap r710 code).2
    have record := Catch.read_env test
    rw [addr,h.hit] at record
    change op {} "decl_env_record_binds"
      [recd.val,nm.val,F.mutability_uninitialized_immutable_0.val,old.val] = yes at marker
    rw [Catch.decl_same record,name,Immutable.before] at marker
    have chosen := (Script.Global.tested (a:=getKey d k)
      (b:=pair Immutable.waiting old.val) r155 rfl).mp marker
    have value := congrArg Subtype.val write
    change finish.val = op {} "env_record_write_decl_env"
      [st.val,ptr.val,nm.val,F.mutability_immutable_0.val,val.val] at value
    rw [addr,name,Immutable.after,input,h.write_eq key Immutable.fixed_ok live] at value
    exact ⟨⟨_,chosen.2.symm⟩,(congrArg (fun z => op {} "out_void" [z]) value).trans
      (Catch.void_eq (Immutable.final h key live).state)⟩

theorem Immutable.init (h : Record st.val l d) (key : Name k)
    (hit : getKey d k = pair Immutable.waiting Concrete.undef) (live : Typed.Invariant.Value st.val x) :
    Response cfg st cx (.node "spec_env_record_initialize_immutable_binding" [l,k,x])
      (normalOut (Immutable.frozen h key live).val emptyRV) := by
  let name : E .t_string := ⟨k,key.typed⟩
  let data : E .t_value := ⟨x,live.typed⟩
  refine ⟨⟨F.spec_env_record_initialize_immutable_binding_3 h.whereAt name data,
    F.out_void_1 (Immutable.frozen h key live),
    node_eq r710 (three_ok (h.state.env_clean h.live) key.clean live.clean),
    Catch.void_eq (Immutable.final h key live).state,
    .red_spec_env_record_initialize_immutable_binding _ (F.value_prim_1 F.undef_0) _ _ _ _ _ _
      h.presence ?_ ?_⟩,fun run code => (Immutable.force h key live run code).2⟩
  · change op {} "decl_env_record_binds"
      [d,k,F.mutability_uninitialized_immutable_0.val,(F.value_prim_1 F.undef_0).val] = yes
    rw [Immutable.before,WithStmt.undef_value]
    apply compute_eq r155 (Catch.four_ok h.bindings.valid.1 key.clean
      (Immutable.waiting_ok.valid (s:=st.val)).1 Catch.undef_clean)
    change some (Concrete.flag (getKey d k == pair Immutable.waiting Concrete.undef)) = some yes
    rw [(T.beq_iff _ _).mpr hit]
    rfl
  · apply Subtype.ext
    change Local.set st.val l d k Immutable.fixed x = op {} "env_record_write_decl_env"
      [st.val,l,k,F.mutability_immutable_0.val,x]
    rw [Immutable.after]
    exact (h.write_eq key Immutable.fixed_ok live).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.force
#print axioms JsProof.JSCert.Source.Immutable.init
