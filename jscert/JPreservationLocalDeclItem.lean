import JPreservationLocalStatement

/-!
Execution of a variable declaration item (JsPrettyRules.v 169–189).
An absent initializer returns its name with no read or write. A present
initializer captures a reference before evaluating the expression, then
uses the resulting store for PutValue. Hoisting is a separate operation.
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

open Switch (Exact direct)
variable {name : E .t_string} {before next : St}

abbrev Item := E (.pair .t_string (.opt .t_expr))
abbrev Items := E (.seq (.pair .t_string (.opt .t_expr)))

theorem name_value (key : Name k) : Value s k := by
  obtain ⟨u,rfl,valid⟩ := key
  exact .primitive (.string u valid)

theorem name_result (state : StateOK post.val) (key : Name name.val) :
    (F.out_ter_2 post name).val = normalOut post.val name.val := by
  change op {} "out_ter" [post.val,op {} "res_normal" [op {} "resvalue_value"
    [op {} "value_prim" [op {} "prim_string" [name.val]]]]] = _
  have box : op {} "value_prim" [op {} "prim_string" [name.val]] = name.val := by
    generalize name.val = a at *
    obtain ⟨u,rfl,valid⟩ := key
    have clean := (name_value (s := post.val) ⟨u,rfl,valid⟩).clean
    rw [compute_eq (v := units u) r440 (single_ok clean) rfl]
    exact compute_eq r1016 (single_ok clean) rfl
  rw [box]
  exact value_out (w := ⟨name.val,(name_value (s := post.val) key).typed⟩)
    state (name_value key)

theorem item_done (state : StateOK post.val) (key : Name name.val) :
    Exact cfg st cx (F.stat_var_decl_item_3_2 name (F.out_void_1 post)) (F.out_ter_2 post name) := by
  have output : (F.out_void_1 post).val = normalOut post.val emptyRV := Catch.void_eq state
  have ok : (F.out_void_1 post).val.ok = true := output.symm ▸
    Outcome.clean (.terminated state (.normal .empty))
  refine Switch.rule (node_eq r973 (both_ok key.clean ok)) (by decide)
    (i := .stat_var_decl_item_3) rfl (.red_stat_var_decl_item_3 _ _ _ _) ?_ ?_
  · intro term out form byp
    exact False.elim (Sequence.cannot_skip byp (by rw [form,output]; rfl) state .empty)
  · intro term out form rule
    cases rule with
    | red_stat_var_decl_item_3 next _ _ k =>
      obtain ⟨same,void⟩ := pair_args (unwrap r973 form).2
      rw [show k = name from Subtype.ext same,show next = post from
        Subtype.ext (Catch.void_input (void.trans output))]

theorem item_write (h : Place next.val l name.val)
    (w : E .t_value) (write : Write cfg next cx (reference l name.val strict) w.val post) :
    Exact cfg st cx (F.stat_var_decl_item_2_3 name (h.ref strict) (F.ret_2 next w))
      (F.out_ter_2 post name) := by
  have final : Exact cfg next cx (F.stat_var_decl_item_3_2 name (F.out_void_1 post))
      (F.out_ter_2 post name) := item_done write.final h.name
  have put : Execution.Derives cfg (.expr next cx
      (F.spec_put_value_2 (h.ref strict) w) (F.out_void_1 post)) := by
    apply (write.put.iff ?_).mpr (Catch.void_eq write.final)
    change op {} _ [(F.resvalue_ref_1 (h.ref strict)).val,w.val] = _
    rw [h.box]
    exact node_eq r855 (both_ok (h.clean _) write.value.clean)
  have ret := ret_value (w := w) write.state write.value
  have ok : (F.ret_2 next w).val.ok = true := by
    rw [ret]
    exact answer_ok write.state (by rw [Shape.canonical w.property]; exact write.value)
  refine direct (node_eq r972 (three_ok h.name.clean (h.clean strict) ok)) (by decide)
    (i := .stat_var_decl_item_2) rfl (by rw [ret]; rfl)
    (.red_stat_var_decl_item_2 _ _ _ _ _ _ _ _ put final.run) ?_
  intro term out form rule
  cases rule with
  | red_stat_var_decl_item_2 where_ _ _ ref data _ o k ran tail =>
    obtain ⟨same,got,res⟩ := triple (unwrap r972 form).2
    obtain ⟨store,input⟩ := read_answer (res.trans ret)
    rw [show where_ = next from Subtype.ext store,show ref = h.ref strict from Subtype.ext got,
      show data = w from Subtype.ext input] at ran
    have written : o = F.out_void_1 post := by
      apply Subtype.ext
      refine (write.put.force ran ?_).trans (Catch.void_eq write.final).symm
      change op {} _ [(F.resvalue_ref_1 (h.ref strict)).val,w.val] = _
      rw [h.box]
      exact node_eq r855 (both_ok (h.clean _) write.value.clean)
    rw [show where_ = next from Subtype.ext store,show k = name from Subtype.ext same,written] at tail
    exact final.unique tail

end JsProof.JSCert.Typed.Invariant.Local
