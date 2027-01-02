import JSourceFormalEnd

/-! The write step consumes SetMutableBinding and then stops at the end of the name list. -/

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

variable {bit : Bool} {name : T}

structure Formal.Write (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l k x : T) (strict : Bool) (post : E .t_state) : Prop where
  place : Place st.val l k
  value : Typed.Invariant.Value st.val x
  final : StateOK post.val
  store : Response cfg st cx (.node "spec_env_record_set_mutable_binding"
    [l,k,x,Concrete.flag strict]) (normalOut post.val emptyRV)

theorem Formal.Write.force (put : Formal.Write cfg st cx l k x strict post) (noNames : xs.args = [])
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_formal_params_3"
      [rest,l,k,xs,Concrete.flag strict,x]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_binding_inst_formal_params_3 run code (quiet rfl) with
  | red_spec_binding_inst_formal_params_3 answer _ _ ys ptr name names mode arg _ write tail =>
    obtain ⟨argsEq,locEq,keyEq,keysEq,strictEq,input⟩ := six (unwrap r527 code).2
    have ok := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have result := put.store.force write (by
      change op {} _ [ptr.val,name.val,arg.val,mode.val] = _
      rw [locEq,keyEq,input,strictEq]
      exact node_eq r711 (Catch.four_ok put.place.live_key put.place.name.clean
        put.value.clean (Branch.boolean_clean _)))
    apply Formal.end_write put.final noNames tail (l:=l) (strict:=strict) (rest:=ys.val)
    change op {} _ [ys.val,ptr.val,names.val,mode.val,answer.val] = _
    rw [locEq,strictEq,keysEq,result]
    have namesOk := keysEq ▸ ok.2.2.2.1
    exact node_eq r528 (Catch.five_ok ok.1 put.place.live_key namesOk (Branch.boolean_clean _)
      (Outcome.clean (.terminated put.final (.normal .empty))))

theorem Formal.Write.run (put : Formal.Write cfg st cx l k x strict post)
    (args : E (.seq .t_value)) {arg : E .t_value} (locEq : env.val = l)
    (keyEq : key.val = k) (input : arg.val = x) :
    Execution.Derives cfg (.expr st cx (F.spec_binding_inst_formal_params_3_6
      args env key F.nil_0 (Branch.bit strict) arg) (F.out_void_1 post)) := by
  refine .red_spec_binding_inst_formal_params_3 (F.out_void_1 post) _ _ _ _ _ _ _ _ _ ?_
    (.red_spec_binding_inst_formal_params_4 _ _ _ _ _ _ _ _
      (.red_spec_binding_inst_formal_params_empty _ _ _ _ _))
  apply (put.store.iff ?_).mpr (Catch.void_eq put.final)
  change op {} _ [env.val,key.val,arg.val,Concrete.flag strict] = _
  rw [locEq,keyEq,input]
  exact node_eq r711 (Catch.four_ok put.place.live_key put.place.name.clean
    put.value.clean (Branch.boolean_clean _))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.Write.force
#print axioms JsProof.JSCert.Source.Formal.Write.run
