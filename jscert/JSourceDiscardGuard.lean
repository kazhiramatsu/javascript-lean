import JSourceReceiverExit
import JSourceDiscardSelect

/-! A normal-only transition cannot consume an exceptional or divergent receipt. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.DiscardSteps
variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out raised : E .t_out} {expr : E .t_ext_expr}
  {l : E .t_object_loc} {x y : E .t_value} {tail : E (.seq .t_value)}
  {idx : E .t_int}

theorem Discard.disjoint {res : E .t_res} (h : Receiver.Jump raised)
    (normal : Execution.normalCompletion res)
    (receipt : (F.out_ter_2 post res).val = raised.val) : False := by
  change op {} "out_ter" [post.val,res.val] = _ at receipt
  rcases h with div | ⟨s,r,eq,_,_,bad⟩
  · rw [div] at receipt
    rw [compute_eq (v := done post.val (Concrete.normal res.val))
      r379 (node_inputs receipt) rfl] at receipt
    exact (by decide : ("out_ter" : String) ≠ "out_div") (T.node.inj receipt).1
  obtain ⟨_,same,clean⟩ := unroll_done (receipt.trans eq)
  rw [Shape.result_stable res.property clean] at same
  exact bad (same ▸ normal)

theorem Discard.route (h : Receiver.Jump raised) (valid : expr.val.ok = true)
    (slot : outAt expr.val = Concrete.present raised.val)
    (free : Concrete.caught expr.val = false) :
    F.out_of_ext_expr_1 expr = F.Some_1 raised ∧ holds (F.abort_1 raised) ∧
      ¬ holds (F.abort_intercepted_expr_1 expr) := by
  refine ⟨?_,h.abort,?_⟩
  · apply Subtype.ext
    change op {} "out_of_ext_expr" [expr.val] = op {} "Some" [raised.val]
    rw [node_eq r70 (single_ok h.clean),compute_eq (v := outAt expr.val) r375 (single_ok valid) rfl]
    exact slot
  · change ¬ op {} "abort_intercepted_expr" [expr.val] = yes
    rw [compute_eq (v := flag (Concrete.caught expr.val)) r75 (single_ok valid) rfl,free]
    exact fun eq => nomatch eq

theorem Discard.invert {k : String} {args : List T}
    (code : expr.val = .node k args) (nonempty : k ≠ "")
    (ok : (candidates k).all covered.contains = true)
    (slot : outAt expr.val = Concrete.present raised.val)
    (run : Execution.Derives cfg (.expr st cx expr out)) :
    out = raised ∨ DiscardSteps.Step cfg (stage k) (.expr st cx expr out) := by
  by_cases same : ActualOut (.expr st cx expr out)
  · change outAt expr.val = Concrete.present out.val at same
    exact .inl (Subtype.ext (singleton (T.node.inj (same.symm.trans slot)).2))
  refine .inr ?_
  cases run with
  | @infer _ xs rule children =>
    have tag : (payload (.expr st cx expr out)).tag = k := congrArg T.tag code
    obtain ⟨i,mem,act⟩ := execution_matching_cases rule (by rw [tag]; exact nonempty) same
    rw [tag] at mem
    have allowed : i ∈ covered := List.contains_iff_mem.mp (List.all_eq_true.mp ok i mem)
    simp only [covered,List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl | rfl | rfl
    · exact DiscardSteps.family06 act children code
    · exact DiscardSteps.family31 act children code
    · exact DiscardSteps.family32 act children code

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Discard.disjoint
#print axioms JsProof.JSCert.Source.Discard.route
#print axioms JsProof.JSCert.Source.Discard.invert
