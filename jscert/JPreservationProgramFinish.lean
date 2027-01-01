import JPreservationProgramVisit

/-!
A declaration-free script containing one statement inherits that
statement's complete effect. A normal empty prefix introduces no
additional value. This also applies when the statement throws.
-/
namespace JsProof.JSCert.Typed.Invariant.Script
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {s : St} {cx : Ctx} {x : ExtProg} {o : Out}
variable {b : Bool} {p t r : T}

theorem finish (state : StateOK t) (complete : Result t r)
    (d : Execution.Derives cfg (.prog s cx x o))
    (code : x.val = .node "prog_2" [emptyRV,done t r]) : o.val = done t r := by
  rcases view d code with abrupt | rule
  · have seen : outAt x.val = present (done t r) := by rw [code]; rfl
    exact singleton (T.node.inj (abrupt.observed.2.symm.trans seen)).2
  change Phase cfg s cx .finish x o at rule
  cases rule with
  | finish after res post saved update =>
    change op {} "prog_2" [saved.val,op {} "out_ter" [after.val,res.val]] = _ at code
    obtain ⟨prior,delivered⟩ := pair_args (unwrap r443 code).2
    obtain ⟨same,eq⟩ := Sequence.read_result (v := res) delivered
    have value := congrArg Subtype.val update
    change post.val = op {} "res_overwrite_value_if_empty" [saved.val,res.val] at value
    change op {} "out_ter" [after.val,post.val] = _
    rw [value,same,prior,eq,Sequence.overwrite (Normal.clean .empty state) (complete.clean state),
      Sequence.empty_fill complete]
    exact emit state complete

theorem completed (bridge : Projects (Execution.Derives cfg))
    (body : Effect cfg s.val cx.val p t r) (d : Execution.Derives cfg (.prog s cx x o))
    (code : x.val = one b p) : o.val = done t r := by
  obtain ⟨mid,run,next⟩ := visit bridge body.state body.context body.source d code
  have got := body.force run
  apply finish body.final body.result next
  change op {} "prog_2" [F.resvalue_empty_0.val,mid.val] = _
  rw [empty_slot,got]
  exact node_eq r443 (both_ok (Normal.clean .empty body.final)
    (Outcome.clean (.terminated body.final body.result)))

theorem statement_entry {stmt : Stmt} (source : Source .t_stat stmt.val) (strict : Bool) :
    (F.prog_intro_2 (Branch.bit strict) (F.sym38 F.nil_0 (F.element_stat_1 stmt))).val =
      one strict stmt.val := by
  have item : (F.element_stat_1 stmt).val = element stmt.val :=
    node_eq (k := "element_stat") r177 (single_ok source.clean)
  change op {} "prog_intro" [flag strict,op {} "&"
    [(F.nil_0 (a := .t_element)).val,(F.element_stat_1 stmt).val]] = _
  rw [nil_code,item]
  have raw : op {} "&" [nilV,element stmt.val] = ls [element stmt.val] :=
    compute_eq r38 (both_ok (Source.clean (Source.nil (a := .t_element))) (elem_source source).clean) rfl
  rw [raw]
  exact node_eq r445 (both_ok (Primitive.clean (.boolean strict)) (Source.clean (.cons (elem_source source) .nil)))

theorem at_entry (body : Effect cfg s.val cx.val p t r) (code : x.val = one b p)
    (observed : o.val = done t r) : Execution.Derives cfg (.prog s cx x o) := by
  let after : St := ⟨t,body.typed⟩
  let res : E .t_res := ⟨r,body.result.typed body.final⟩
  let stmt : Stmt := ⟨p,body.statement⟩
  have same : o = F.out_ter_2 after res := Subtype.ext (observed.trans (emit body.final body.result).symm)
  have run : Execution.Derives cfg (.stat s cx stmt (F.out_ter_2 after res)) := by
    apply Runs.typed
    change Runs cfg _ _ _ (op {} "out_ter" [t,r])
    rw [emit body.final body.result]
    exact body.witness
  have correction : res = F.res_overwrite_value_if_empty_2 F.resvalue_empty_0 res := by
    apply Subtype.ext
    change r = op {} "res_overwrite_value_if_empty" [F.resvalue_empty_0.val,r]
    rw [empty_slot,Sequence.overwrite (Normal.clean .empty body.final)
      (body.result.clean body.final),Sequence.empty_fill body.result]
  have start : x = (F.prog_intro_2 (Branch.bit b)
      (F.sym38 F.nil_0 (F.element_stat_1 stmt)) : ExtProg) :=
    Subtype.ext (code.trans (statement_entry (stmt := stmt) body.source b).symm)
  rw [start,same]
  exact .red_prog_cons s cx (Branch.bit b) (F.element_stat_1 stmt) F.nil_0 _
    _ (.red_prog_nil _ _ _) (.red_prog_1_stat s s cx stmt F.resvalue_empty_0 _ _ run
      (.red_prog_2 s after cx res res F.resvalue_empty_0 correction))

theorem execution_iff (bridge : Projects (Execution.Derives cfg))
    (body : Effect cfg s.val cx.val p t r) (code : x.val = one b p) :
    Execution.Derives cfg (.prog s cx x o) ↔ o.val = done t r :=
  ⟨fun d => completed bridge body d code,at_entry body code⟩

theorem certify (bridge : Projects (Execution.Derives cfg))
    (body : Effect cfg s.val cx.val p t r) (code : x.val = one b p)
    (d : Execution.Derives cfg (.prog s cx x o)) : Certified (.prog s cx x o) s.val cx.val t r := by
  have value := completed bridge body d code
  have result : Outcome o.val := value.symm ▸ Outcome.terminated body.final body.result
  have src : Code s.val .t_ext_prog x.val := code.symm ▸ Code.prog (one_source b body.source)
  exact ⟨entered body.state body.context src,⟨result.clean,result⟩,value,
    body.final,body.context.later body.frame,body.frame,body.result⟩

end JsProof.JSCert.Typed.Invariant.Script
