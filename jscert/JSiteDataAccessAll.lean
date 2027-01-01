import JSiteDataAccessHosted

/-!
The heap check predicts OutputOK on every actual result of a read from
this single externally installed property, including the negative case.
The claim does not require every unrelated heap to pass the same check.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {name : Text} {cfg : Input} {s : State} {v : Objects.Value} {out : E .t_out}
  (good : Text.Representable name)

structure ReadResult (cfg : Input) (s : State) (expr : E .t_expr) (out : E .t_out)
    (v : Objects.Value) : Prop where
  source : Invariant.Source .t_stat (F.stat_expr_1 expr).val
  input : InputOK (.stat s cx (F.stat_expr_1 expr) out)
  checked : Inspection.Certified cfg (.stat s cx (F.stat_expr_1 expr) out)
  exact : out.val = normalOut s.val (.val v)
  unchanged : out.val.atN 0 = s.val
  status : checkTables s.val = true ↔ OutputOK (.stat s cx (F.stat_expr_1 expr) out)

theorem Hosted.result (table : NoSymbols.Tables cfg) (h : Hosted cfg s good.1 v)
    {e : E .t_expr} (target : Local.Target cfg s cx e.val s (PropertyRef.raw 21 name false))
    (run : Execution.Derives cfg (.stat s cx (F.stat_expr_1 e) out)) :
    ReadResult cfg s e out v := by
  have same := (h.target_iff good target).mp run
  have source : Invariant.Source .t_stat (F.stat_expr_1 e).val := by
    change Invariant.Source .t_stat (op {} "stat_expr" [e.val])
    rw [node_eq (xs:=[e.val]) r918 (single_ok target.source.clean)]
    exact .node rfl (.group29 .stat_expr_1) r918 (.args target.source .noArgs)
  have input : InputOK (.stat s cx (F.stat_expr_1 e) out) :=
    entered h.state h.context (.stat source)
  refine ⟨source,input,(NoSymbols.execution_iff table (NoSymbols.ofInput input)).mp run,same,
    by rw [same]; rfl,?_⟩
  have eq : out = DataGet.result s v true true true :=
    Subtype.ext (same.trans (DataGet.normal h.state.clean v true true true).symm)
  subst out
  exact h.check_iff

theorem Hosted.reads (bridge : Projects (Execution.Derives cfg)) (table : NoSymbols.Tables cfg)
    (h : Hosted cfg s good.1 v)
    (run : Execution.Derives cfg (.stat s cx (statement good.1) out)) :
    ReadResult cfg s (member good.1) out v ∧ ReadResult cfg s (computed good.1) out v :=
  ⟨h.result good table (h.member_target good bridge) run,
    h.result good table (h.computed_target good bridge) ((h.same_derivations good bridge).mp run)⟩

theorem Hosted.statement_check (bridge : Projects (Execution.Derives cfg))
    (h : Hosted cfg s good.1 v) :
    checkTables s.val = true ↔
      ∀ result, Execution.Derives cfg (.stat s cx (statement good.1) result) →
        OutputOK (.stat s cx (statement good.1) result) := by
  constructor
  · intro check result run
    have same : result = DataGet.result s v true true true := Subtype.ext
      (((h.statement_iff good bridge).mp run).trans (DataGet.normal h.state.clean v true true true).symm)
    subst result
    exact h.check_iff.mp check
  · exact fun all => h.check_iff.mpr (all _ (evaluate h.both.execution))

theorem Hosted.check_evaluation (bridge : Projects (Execution.Derives cfg))
    (h : Hosted cfg s good.1 v) :
    checkTables s.val = true ↔ Local.Evaluation cfg s cx (member good.1).val s (.val v) :=
  ⟨h.evaluated good bridge,fun eval => h.check_iff.mpr (h.exact.mpr eval.result)⟩

end JsProof.JSCert.Typed.Invariant.PropertyRead
