import JPreservationLocalEvaluate
import JPreservationLocalLaws

/-!
An assignment stores the value *after* evaluating the right hand side.
It returns that value, not the empty slot supplied by PutValue. The
target reference need not have been evaluated in the store receiving
the write.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post : St} {p : E .t_expr} {req : E (.request .t_value)} {r : Branch.Receipt}

structure Write (cfg : Input) (st : St) (cx : Ctx) (target v : T) (post : St) : Prop where
  state : StateOK st.val
  slot : Normal st.val target
  value : Value st.val v
  final : StateOK post.val
  frame : Later st.val post.val
  put : Response cfg st cx (.node "spec_put_value" [target,v]) (normalOut post.val emptyRV)

theorem Cell.write (cell : Cell st.val l d k free old) (value : Value st.val v) (strict : Bool) :
    Write cfg st cx (reference l k strict) v (cell.after value) :=
  ⟨cell.state,.reference (cell.place.valid strict),value,
    (cell.install cell.name free value).state,(cell.edited k (mode free) v).later,
    cell.put strict value⟩

theorem normal_slot {a : E .t_resvalue} (state : StateOK s) (slot : Normal s x)
    (h : (F.res_normal_1 a).val = result "normal" x) : a.val = x := by
  change op {} "res_normal" [a.val] = _ at h
  have ok := node_inputs h
  rw [compute_eq (v := result "normal" a.val) r472 ok rfl] at h
  have same : asVal a.val = asVal x := (triple (T.node.inj h).2).2.1
  have clean : a.val.ok = true := by simpa using ok
  rw [Shape.value_stable a.property clean,Shape.normal_stable slot state] at same
  exact same

theorem Write.stored (h : Write cfg st cx x v post) : Value post.val v := h.value.later h.frame

theorem Write.finished (h : Write cfg st cx x v post)
    (step : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_assign_5" [v,normalOut post.val emptyRV]) :
    out.val = normalOut post.val v := by
  cases at_expr_assign_5 step code (quiet_normal rfl h.final .empty) with
  | red_expr_assign_5_return _ next _ _ item =>
    obtain ⟨value,seen⟩ := pair_args (unwrap r221 code).2
    have eq := (read_normal seen).1
    rw [show next = post from Subtype.ext eq]
    refine (value_out (w := item) h.final (by rw [value]; exact h.stored)).trans ?_
    rw [value]

theorem Write.force {entry : St} (h : Write cfg st cx x v post)
    (run : Execution.Derives cfg (.expr entry cx e out))
    (code : e.val = .node "expr_assign_4" [result "normal" x,answer st.val v]) :
    out.val = normalOut post.val v := by
  cases at_expr_assign_4 run code (quiet rfl) with
  | red_expr_assign_4_put_value _ current _ a value o _ put tail =>
    obtain ⟨target,reply⟩ := pair_args (unwrap r220 code).2
    obtain ⟨when_,rhs⟩ := read_answer reply
    have chosen := normal_slot (a := a) h.state h.slot target
    have same : current = st := Subtype.ext when_
    rw [same] at put tail
    have written : o.val = normalOut post.val emptyRV := by
      apply h.put.force put
      change op {} _ [a.val,value.val] = _
      rw [chosen,rhs]
      exact node_eq r855 (both_ok (h.slot.clean h.state) h.value.clean)
    apply h.finished tail
    change op {} _ [value.val,o.val] = _
    rw [rhs,written]
    exact node_eq r221 (both_ok h.value.clean (Outcome.clean (.terminated h.final (.normal .empty))))

theorem Write.run {entry : St} {a : E .t_resvalue} {w : E .t_value}
    (h : Write cfg st cx x v post) (target : a.val = x) (input : w.val = v) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_4_2 a (F.ret_2 st w))
      (F.out_ter_2 post w)) := by
  let empty : E .t_resvalue := ⟨emptyRV,(Normal.empty (s := post.val)).typed h.final⟩
  refine .red_expr_assign_4_put_value _ _ _ _ _ (F.out_ter_2 post empty) _ ?_
    (.red_expr_assign_5_return _ _ _ _ _)
  apply (h.put.iff ?_).mpr (emit_normal h.final .empty)
  change op {} _ [a.val,w.val] = _
  rw [target,input]
  exact node_eq r855 (both_ok (h.slot.clean h.state) h.value.clean)

end JsProof.JSCert.Typed.Invariant.Local
