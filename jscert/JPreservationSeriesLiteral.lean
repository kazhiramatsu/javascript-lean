import JPreservationSeriesExecution
import JPreservationGlobalLoop

/-!
Use the actual Literal judgment, including all of its representability
conditions. The arguments below are syntax trees. There is no assumption
that a textual spelling exists for every internal Number value.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}
variable {file : Prog} {raw : List T}

variable {l : T}

def expr (l : T) := T.node "expr_literal" [l]
def evaluate (l : T) := T.node "stat_expr" [expr l]
def raise (l : T) := T.node "stat_throw" [expr l]
def beforeLoop (guard jump : Bool) :=
  Loop.loop nilV (Branch.literal guard).val (Loop.bodyOf jump)
def afterLoop (guard jump : Bool) := Loop.literalLoop guard (Loop.bodyOf jump)

theorem expr_source (value : Literal l v) : Source .t_expr (expr l) :=
  (Atom.literal (c := nilV) value).source

theorem expr_typed (value : Literal l v) : Has .t_expr (expr l) :=
  has_op (.group12 .expr_literal_1) (.cons value.typed .nil)
    (node_eq r256 (single_ok value.source.clean))

theorem eval_source (value : Literal l v) : Source .t_stat (evaluate l) :=
  .node rfl (.group29 .stat_expr_1) r918 (.args (expr_source value) .noArgs)

theorem eval_typed (value : Literal l v) : Has .t_stat (evaluate l) :=
  has_op (.group29 .stat_expr_1) (.cons (expr_typed value) .nil)
    (node_eq r918 (single_ok (expr_source value).clean))

theorem raise_source (value : Literal l v) : Source .t_stat (raise l) :=
  .node rfl (.group30 .stat_throw_1) r960 (.args (expr_source value) .noArgs)

theorem raise_typed (value : Literal l v) : Has .t_stat (raise l) :=
  has_op (.group30 .stat_throw_1) (.cons (expr_typed value) .nil)
    (node_eq r960 (single_ok (expr_source value).clean))

theorem literal_normal (bridge : Projects (Execution.Derives cfg)) (value : Literal l v)
    (state : StateOK st.val) (context : Context st.val cx.val) :
    Effect cfg st.val cx.val (evaluate l) st.val (result "normal" v) :=
  segment (s := st) (c := cx) (p := ⟨_,eval_typed value⟩)
    bridge state context (eval_source value) (.eval (.literal value)) st.property

theorem literal_throw (bridge : Projects (Execution.Derives cfg)) (value : Literal l v)
    (state : StateOK st.val) (context : Context st.val cx.val) :
    Effect cfg st.val cx.val (raise l) st.val (result "throw" v) :=
  segment (s := st) (c := cx) (p := ⟨_,raise_typed value⟩)
    bridge state context (raise_source value) (.throwExpr (.literal value)) st.property

theorem literal_info (strict : Bool) (value : Literal l v) :
    annotate (flag strict) [] l = l ∧ collectVars l = [] := by
  cases value <;> simp [annotate,collectVars,atom,flag,num,units]

theorem Alignment.eval (h : Alignment strict raw xs) (value : Literal l v) :
    Alignment strict (raw ++ [evaluate l]) (xs ++ [evaluate l]) := by
  refine h.push (eval_source value) (eval_typed value) ?_ ?_
  · simp [annotate,evaluate,expr,(literal_info strict value).1]
  · simp [collectVars,evaluate,expr,(literal_info strict value).2]

theorem Alignment.raise (h : Alignment strict raw xs) (value : Literal l v) :
    Alignment strict (raw ++ [Series.raise l]) (xs ++ [Series.raise l]) := by
  refine h.push (raise_source value) (raise_typed value) ?_ ?_
  · simp [annotate,Series.raise,expr,(literal_info strict value).1]
  · simp [collectVars,Series.raise,expr,(literal_info strict value).2]

theorem Alignment.loop (h : Alignment strict raw xs) (guard jump : Bool) :
    Alignment strict (raw ++ [beforeLoop guard jump]) (xs ++ [afterLoop guard jump]) :=
  h.push (before guard jump).source (before guard jump).typed
    (loop_annotation strict guard jump) (no_variables guard jump)

end JsProof.JSCert.Typed.Invariant.Script.Series
