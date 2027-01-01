import JPreservationLoopRecurrent
import JPreservationLoopExample

/-!
Two concrete source statements. The first jumps back via continue
inside a block. The second returns normally from each empty body.
Both have a real evaluation of the test and of each selected body,
including normal completion and abrupt completion with a target.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c p r o : T} {st : St} {cx : Ctx}

def againStmt := T.node "stat_continue" [emptyLab]
def bodyOf (jump : Bool) := Sequence.block (if jump then [againStmt] else [])
def repeatStmt (jump : Bool) := literalLoop true (bodyOf jump)

theorem continue_statement (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val) :
    Effect cfg st.val cx.val againStmt st.val (result "continue") := by
  have source : Source .t_stat againStmt :=
    .node rfl (.group28 .stat_continue_1) r908 (.args .emptyLabel .noArgs)
  have typed : Has .t_stat againStmt :=
    has_op (.group28 .stat_continue_1) (.cons .nullary .nil)
      (node_eq r908 (single_ok (Source.clean .emptyLabel)))
  exact segment (s := st) (c := cx) (p := ⟨againStmt,typed⟩) bridge state context source
    (.continued (.inl rfl)) st.property

theorem repeating_body (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val) (jump : Bool) :
    ∃ r, Effect cfg st.val cx.val (bodyOf jump) st.val r ∧ mode plain r = .again := by
  cases jump with
  | false => exact ⟨_,(Sequence.Block.empty cfg st cx state context).effect,rfl⟩
  | true =>
    have d := continue_statement (st := st) (cx := cx) bridge state context
    exact ⟨_,(Sequence.singleton_block d).effect,repeat_target _ _ _ rfl⟩

theorem stationary (test : Branch.Test cfg s c (Branch.literal true).val s true)
    (body : Effect cfg s c p s r) (reentry : mode plain r = .again) :
    Recurrent cfg c plain (Branch.literal true).val p (fun t _ => t = s) := by
  intro t _ _ eq
  subst t
  exact ⟨s,r,⟨s,test,body⟩,reentry,rfl⟩

theorem stationary_no_run (test : Branch.Test cfg s c (Branch.literal true).val s true)
    (body : Effect cfg s c p s r) (reentry : mode plain r = .again) :
    ¬Runs cfg s c (literalLoop true p) o :=
  Recurrent.no_run (stationary test body reentry) (literal_ready test body.source body.statement) rfl

theorem repeating (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val) (jump : Bool) :
    Source .t_stat (repeatStmt jump) ∧ Has .t_stat (repeatStmt jump) ∧
      ∀ out, ¬Runs cfg st.val cx.val (repeatStmt jump) out := by
  have test := Branch.literal_test (s := st) (c := cx) bridge state context true
  obtain ⟨r,body,again⟩ := repeating_body (st := st) (cx := cx) bridge state context jump
  have ready := literal_ready test body.source body.statement
  exact ⟨ready.source,ready.toProgram.typed,fun _ => stationary_no_run test body again⟩

end JsProof.JSCert.Typed.Invariant.Loop
