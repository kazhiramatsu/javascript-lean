import JPreservationSeriesSplit

/-!
A normal prior value is used only when the latest statement's value is
empty. In the program judgment this overwrite applies even to abrupt
results. For a well-formed throw the value is already present.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}


theorem captured (abrupt : AbruptAt e out) (hit : caught e.val = true) : False := by
  apply abrupt.allowed
  change op {} "abort_intercepted_prog" [e.val] = yes
  rw [compute_eq (v := flag (caught e.val)) r76 (single_ok abrupt.observed.1) rfl,hit]
  rfl

theorem merged (state : StateOK t) (old : Saved t v) (complete : Result t r)
    (run : Execution.Derives cfg (.prog st cx e out))
    (code : e.val = .node "prog_2" [v,done t r]) :
    out.val = done t (fill v r) := by
  rcases view run code with abrupt | phase
  · exact False.elim (captured abrupt (by rw [code]; rfl))
  change Phase cfg st cx .finish e out at phase
  cases phase with
  | finish after res post saved update =>
    obtain ⟨prior,delivered⟩ := pair_args (unwrap r443 code).2
    obtain ⟨same,eq⟩ := read_result (v := res) delivered
    have value := congrArg Subtype.val update
    change post.val = op {} "res_overwrite_value_if_empty" [saved.val,res.val] at value
    change op {} "out_ter" [after.val,post.val] = _
    rw [value,same,prior,eq,overwrite (old.normal.clean state) (complete.clean state)]
    exact emit state (preserve old complete)

theorem skipped (abrupt : Abrupt r)
    (run : Execution.Derives cfg (.prog st cx e out))
    (code : e.val = .node "prog_1" [done t r,element p]) :
    out.val = done t r := by
  rcases view run code with stop | phase
  · have selected : outAt e.val = present (done t r) := by rw [code]; rfl
    exact singleton (T.node.inj (stop.observed.2.symm.trans selected)).2
  change Phase cfg st cx .element e out at phase
  cases phase with
  | decl => exact False.elim (decl_ne (pair_args (unwrap r442 code).2).2)
  | statement =>
    have normal := (normal_stored (pair_args (unwrap r442 code).2).1).2
    rw [normal] at abrupt
    exact False.elim (abrupt rfl)

theorem last_result (last : Last cfg t cx.val r p u q)
    (run : Execution.Derives cfg (.prog st cx e out))
    (code : e.val = .node "prog_1" [done t r,element p]) :
    out.val = done u q := by
  cases last with
  | skip abrupt _ _ => exact skipped abrupt run code
  | @evaluate prior _ _ latest saved effect =>
    obtain ⟨mid,_,_,_,active,next,stage⟩ := across effect.state saved run code
    have result := effect.force active
    apply merged effect.final (saved.later effect.frame) effect.result next
    rw [stage,result]
    exact node_eq r443 (both_ok (saved.normal.clean effect.state)
      (Outcome.clean (.terminated effect.final effect.result)))

end JsProof.JSCert.Typed.Invariant.Script.Series
