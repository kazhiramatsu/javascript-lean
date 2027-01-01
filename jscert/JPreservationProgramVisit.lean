import JPreservationProgram

/-!
Recover the actual statement derivation from a one-element program.
The prefix is forced to be the empty program using the canonical list
spine. Its normal empty return must be consumed rather than propagated.
-/
namespace JsProof.JSCert.Typed.Invariant.Script
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

def element (p : T) := T.node "element_stat" [p]
def one (strict : Bool) (p : T) := program (flag strict) [element p]

variable {cfg : Input} {s : St} {cx : Ctx} {x : ExtProg} {o : Out}
variable {b : Bool} {p : T}

theorem elem_source (source : Source .t_stat p) : Source .t_element (element p) :=
  .node rfl (.group10 .element_stat_1) r177 (.args source .noArgs)

theorem one_source (strict : Bool) (source : Source .t_stat p) : Source .t_prog (one strict p) :=
  .node rfl (.group15 .prog_intro_2) r445
    (.args (.flag strict) (.args (.cons (elem_source source) .nil) .noArgs))

theorem read_last {front : Elements} {last : E .t_element}
    (h : (F.sym38 front last).val = ls [element p]) :
    front.val = nilV ∧ last.val = element p := by
  change op {} "&" [front.val,last.val] = _ at h
  have ok := node_inputs h
  have form := Shape.list_form front.property rfl (Shape.both ok).1
  have eval : op {} "&" [front.val,last.val] = ls (front.val.args ++ [last.val]) :=
    compute_eq r38 ok rfl
  obtain ⟨empty,same⟩ := Sequence.snoc_inj (ys := []) (T.node.inj (eval.symm.trans h)).2
  rw [empty] at form
  exact ⟨form,same⟩

theorem nil_code : (F.nil_0 (a := .t_element)).val = nilV := compute_eq r321 rfl rfl

theorem empty_slot : F.resvalue_empty_0.val = emptyRV :=
  node_eq (k := "resvalue_empty") (xs := []) r482 rfl

theorem step (state : StateOK s.val) (d : Execution.Derives cfg (.prog s cx x o))
    (code : x.val = .node "prog_1" [normalOut s.val emptyRV,element p]) :
    ∃ mid : Out, Runs cfg s.val cx.val p mid.val ∧
      Execution.Derives cfg (.prog s cx (F.prog_2_2 F.resvalue_empty_0 mid) o) := by
  rcases view d code with abrupt | rule
  · exact False.elim (abrupt.normal (by rw [code]; rfl) state .empty)
  change Phase cfg s cx .element x o at rule
  cases rule with
  | decl t v name params body =>
    change op {} "prog_1" [_,op {} "element_func_decl" [name.val,params.val,body.val]] = _ at code
    have bad := (pair_args (unwrap r442 code).2).2
    exact False.elim ((by decide : ("element_func_decl" : String) ≠ "element_stat")
      (unwrap r176 bad).1)
  | statement t stmt v mid _ active next =>
    change op {} "prog_1"
      [op {} "out_ter" [t.val,op {} "res_normal" [v.val]],op {} "element_stat" [stmt.val]] = _ at code
    obtain ⟨prior,name⟩ := pair_args (unwrap r442 code).2
    obtain ⟨same,slot⟩ := Shape.read_slot v.property .empty state prior
    have term := singleton (unwrap r177 name).2
    cases (Subtype.ext same : t = s)
    cases (Subtype.ext (slot.trans empty_slot.symm) : v = F.resvalue_empty_0)
    exact ⟨mid,Runs.adjust active rfl rfl term rfl,next⟩

theorem visit (bridge : Projects (Execution.Derives cfg))
    (state : StateOK s.val) (context : Context s.val cx.val) (source : Source .t_stat p)
    (d : Execution.Derives cfg (.prog s cx x o)) (code : x.val = one b p) :
    ∃ mid : Out, Runs cfg s.val cx.val p mid.val ∧
      Execution.Derives cfg (.prog s cx (F.prog_2_2 F.resvalue_empty_0 mid) o) := by
  unfold one program at code
  rcases view d code with abrupt | rule
  · exact False.elim (abrupt.empty (by rw [code]; rfl))
  change Phase cfg s cx .elements x o at rule
  cases rule with
  | nil strict =>
    change op {} "prog_intro" [strict.val,(F.nil_0 (a := .t_element)).val] = _ at code
    have impossible := (pair_args (unwrap r445 code).2).2
    rw [nil_code] at impossible
    cases impossible
  | append strict last front prior _ left right =>
    change op {} "prog_intro" [strict.val,(F.sym38 front last).val] = _ at code
    obtain ⟨flagEq,items⟩ := pair_args (unwrap r445 code).2
    obtain ⟨empty,final⟩ := read_last (front := front) (last := last) items
    have start : (F.prog_intro_2 strict front).val = program (flag b) [] := by
      change op {} "prog_intro" [strict.val,front.val] = _
      rw [flagEq,empty]
      exact node_eq r445 (both_ok (Primitive.clean (.boolean b)) (Source.clean (Source.nil (a := .t_element))))
    have known : Segment s.val cx.val .t_ext_prog (program (flag b) []) s.val (result "normal") :=
      .empty b
    have exactPrior := (known.certify (j := .prog s cx (F.prog_intro_2 strict front) prior) state context
      (congrArg (Command.run _ _ .t_ext_prog) start) (bridge.trace left)).exact
    change prior.val = normalOut s.val emptyRV at exactPrior
    apply step state right
    change op {} "prog_1" [prior.val,last.val] = _
    rw [exactPrior,final]
    exact node_eq r442 (both_ok (Outcome.clean (.terminated state (.normal .empty)))
      (elem_source source).clean)

end JsProof.JSCert.Typed.Invariant.Script
