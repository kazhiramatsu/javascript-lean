import JSourceReceiverRead

/-! The expression statement preserves a propagated abrupt result.
    Separate the normal return constructor from the reply carrying
    an output before testing the statement's propagation guards. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


variable {raised : E .t_out} {req : E (.request .t_value)}
  {ans : E (.reply .t_value)} {ref : E .t_ref} {entry : E .t_state}

theorem Receiver.Jump.last {code : E .t_ext_stat}
    (shape : code.val = .node "stat_expr_1" [.node "specret_out" [raised.val]])
    (run : Execution.Derives cfg (.stat entry cx code out)) :
    out = raised := by
  rcases Control.reveal run shape (by decide) with bypass | direct
  · exact Subtype.ext (bypass.selected (by rw [shape]; rfl))
  cases direct with
  | red_stat_expr_1 _ later _ item =>
    have reply : (F.ret_2 later item).val = .node "specret_out" [raised.val] :=
      singleton (unwrap r919 shape).2
    change op {} "ret" [later.val,item.val] = _ at reply
    rw [compute_eq (v := answer later.val item.val) r486 (node_inputs reply) rfl] at reply
    exact False.elim ((by decide : ("specret_val" : String) ≠ "specret_out")
      (T.node.inj reply).1)

theorem Receiver.Jump.exit (h : Receiver.Jump raised) :
    Execution.Derives cfg (.stat entry cx (F.stat_expr_1_1 (abnormal .t_value raised)) out) ↔
      out = raised := by
  let code := F.stat_expr_1_1 (abnormal .t_value raised)
  have shape : code.val = .node "stat_expr_1" [.node "specret_out" [raised.val]] :=
    node_eq (xs := [.node "specret_out" [raised.val]]) r919 (single_ok (by simp [T.ok,h.clean]))
  refine ⟨Receiver.Jump.last shape,?_⟩
  intro eq
  subst out
  have clean : code.val.ok = true := by simp [shape,T.ok,h.clean]
  apply Execution.Derives.red_stat_abort
  · apply Subtype.ext
    change op {} "out_of_ext_stat" [code.val] = op {} "Some" [raised.val]
    rw [node_eq r70 (single_ok h.clean)]
    apply compute_eq r378 (single_ok clean)
    rw [shape]
    rfl
  · exact h.abort
  · change ¬ op {} "abort_intercepted_stat" [code.val] = yes
    rw [compute_eq (v := no) r78 (single_ok clean) (by rw [shape]; rfl)]
    exact fun h => nomatch h
  · change Execution.canPropagate code
    unfold Execution.canPropagate
    rw [shape]
    rintro (found|found)
    · exact (by decide : ("stat_expr_1" : String) ≠ "stat_try_1") found.1
    · exact (by decide : ("stat_expr_1" : String) ≠ "stat_for_5") found.1

theorem Receiver.Jump.reply (h : Receiver.Jump raised)
    (get : ∀ o, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) o) ↔
      o = raised) :
    Receiver.Deref cfg st cx l key ans ↔ ans = abnormal .t_value raised := by
  constructor
  · rintro ⟨result,read,tail⟩
    rw [(get result).mp read] at tail
    exact h.selected (node_eq r763 (single_ok h.clean)) tail
  · rintro rfl
    exact ⟨raised,(get _).mpr rfl,h.resume⟩

theorem Receiver.Jump.statement (h : Receiver.Jump raised)
    (target : Local.Target cfg entry cx e.val st (PropertyRef.raw i word strict))
    (state : StateOK st.val) (addr : l.val = loc i) (name : key.val = units word)
    (get : ∀ o, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) o) ↔
      o = raised) :
    Execution.Derives cfg (.stat entry cx (F.stat_expr_1 e) out) ↔ out = raised := by
  rw [Receiver.with_tail target state addr name]
  constructor
  · rintro ⟨answer,read,tail⟩
    rw [(h.reply get).mp read] at tail
    exact h.exit.mp tail
  · exact fun eq => ⟨_,(h.reply get).mpr rfl,h.exit.mpr eq⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.Jump.last
#print axioms JsProof.JSCert.Source.Receiver.Jump.exit
#print axioms JsProof.JSCert.Source.Receiver.Jump.reply
#print axioms JsProof.JSCert.Source.Receiver.Jump.statement
