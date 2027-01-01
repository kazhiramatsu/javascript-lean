import JPreservationBridgeTriedHandler
import JPreservationNumericWhile

/-!
The statement after the conditional runs only at counter zero. The
second visit to the conditional consults the newly incremented binding,
uses the restored execution context, and leaves the expression dead.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}


open Posted (Jump)
open Total.Heap
variable {n : Nat}

theorem Program.first (p : Program)
    (bridge : Projects (Execution.Derives cfg))
    (read : Local.Evaluation cfg st cx (Local.identifier p.key) st (num (.ofNat 0)))
    (alloc : Allocation st.val n) :
    Effect cfg st.val cx.val p.body st.val (result "normal" (scalar p.prior.value)) := by
  have test := read.test bridge
  rw [show Branch.truth (num (.ofNat 0)) = false by decide +kernel] at test
  obtain ⟨_,_,route⟩ := p.route.effect p.again bridge read.state read.context alloc
  have form := (Sequence.singleton_block route).effect
  have bypass := Branch.compose test (.skip form.source form.statement)
  have last := Series.literal_normal (st := st) (cx := cx) bridge p.prior.literal
    read.state read.context
  have all := (Sequence.singleton_block bypass).then_do (.inl rfl) last
  rw [Sequence.empty_fill last.result] at all
  exact all.effect

theorem Program.second (p : Program)
    (bridge : Projects (Execution.Derives cfg))
    (read : Local.Evaluation cfg st cx (Local.identifier p.key) st (num (.ofNat 1)))
    (alloc : Allocation st.val n) :
    ∃ post, Extension st post n p.route.count ∧
      Effect cfg st.val cx.val p.body post.val (Numeric.transfer p.again) := by
  have test := read.test bridge
  rw [show Branch.truth (num (.ofNat 1)) = true by decide +kernel] at test
  obtain ⟨next,ext,route⟩ := p.route.effect p.again bridge read.state read.context alloc
  have take := Branch.compose test
    (.positive (Sequence.singleton_block route).effect .none Branch.absent_stat)
  let dead : Stmt := ⟨_,Series.eval_typed p.prior.literal⟩
  have abrupt : Sequence.Abrupt (Numeric.transfer p.again) := by
    cases p.again <;> unfold Sequence.Abrupt <;> decide
  have all := (Sequence.singleton_block take).unreachable abrupt [dead] (by
    intro item member
    rw [List.mem_singleton.mp member]
    exact Series.eval_source p.prior.literal)
  exact ⟨next,ext,all.effect⟩

theorem Program.shape (p : Program) (bridge : Projects (Execution.Derives cfg)) :
    Source .t_stat p.body ∧ Has .t_stat p.body := by
  have st := initial_typed_state
  have alloc : Allocation F.state_initial_0.val 1 := state_projection.symm ▸ allocation_start
  obtain ⟨_,_,route⟩ := p.route.effect (st := F.state_initial_0) (cx := Global.entry false)
    p.again bridge st (Global.entry_context false) alloc
  have form := (Sequence.singleton_block route).effect
  have src := Local.identifier_source p.named
  have program : Source .t_stat p.branch :=
    .node rfl (.group29 .stat_if_3) r932 (.args src (.args form.source (.args .none .noArgs)))
  let cmd : Stmt := ⟨_,has_op (.group29 .stat_if_3)
    (.cons (Local.identifier_typed p.named) (.cons form.statement (.cons Branch.absent_stat .nil)))
    (node_eq r932 (three_ok src.clean form.source.clean
      (Source.clean (.none (a := .t_stat)))))⟩
  let dead : Stmt := ⟨_,Series.eval_typed p.prior.literal⟩
  let first := F.sym47 cmd F.nil_0
  have rest := Series.eval_source p.prior.literal
  have raw : first.val = ls [p.branch] := Sequence.singleton_list program.clean
  have one : Source (.seq .t_stat) (ls [p.branch]) := .cons program .nil
  have next := Sequence.append_code (front := first) (last := dead) raw one rest
  have code := Sequence.block_code next (Sequence.list_source one rest)
  have typed := (F.stat_block_1 (F.sym41 first (F.sym47 dead F.nil_0))).property
  rw [code] at typed
  exact ⟨Sequence.block_source (Sequence.list_source one rest),typed⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
