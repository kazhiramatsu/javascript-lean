import JPreservationBridgeOuter

/-! A break or continue to outer is not consumed by the inner loop.
    The state is unchanged and the exact completion value crosses it. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)

theorem jump_effect (j : Jump) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val (jump j) st.val (encode ⟨kind j,none⟩) := by
  have valid : Label name := Labeled.named_label key_ok
  cases j with
  | stop =>
    have typed : Has .t_stat (jump .stop) :=
      has_op (.group28 .stat_break_1) (.cons valid.typed .nil)
        (node_eq r907 (single_ok valid.clean))
    exact segment (s := st) (c := cx) (p := ⟨_,typed⟩) bridge hs hc
      (.node rfl (.group28 .stat_break_1) r907 (.args key_source .noArgs))
      (.stopped valid) st.property
  | more =>
    have typed : Has .t_stat (jump .more) :=
      has_op (.group28 .stat_continue_1) (.cons valid.typed .nil)
        (node_eq r908 (single_ok valid.clean))
    exact segment (s := st) (c := cx) (p := ⟨_,typed⟩) bridge hs hc
      (.node rfl (.group28 .stat_continue_1) r908 (.args key_source .noArgs))
      (.continued valid) st.property

theorem Nested.body_effect (p : Nested) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val p.body st.val (encode ⟨kind p.transfer,output p.before⟩) := by
  have before := arm_plan (st := st) (cx := cx) bridge hs hc p.before
  have jump := before.next (saved p.before _)
    (jump_effect (st := st) (cx := cx) p.transfer bridge hs hc)
  rw [Posted.fill_result] at jump
  have tail := arm_plan (st := st) (cx := cx) bridge hs hc p.after
  have abrupt : Sequence.Abrupt (encode ⟨kind p.transfer,none.or (output p.before)⟩) := by
    intro normal
    have bad : kind p.transfer = .normal := (is_normal _).mp normal
    cases e : p.transfer <;> rw [e] at bad <;> contradiction
  exact (jump.skip abrupt tail.each).asBlock.effect

theorem mismatch (j : Jump) (v : Option Scalar) :
    Loop.mode Loop.plain (encode ⟨kind j,v⟩) = .propagate := by
  cases j <;> rfl

theorem Nested.pre_effect (p : Nested) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val (p.pre Loop.plain) st.val (encode ⟨kind p.transfer,output p.before⟩) := by
  have body := p.body_effect (st := st) (cx := cx) bridge hs hc
  have test := Branch.literal_test (s := st) (c := cx) bridge hs hc true
  have ready := Loop.literal_ready test body.source body.statement
  have step : Loop.Iteration cfg st.val cx.val (Branch.literal true).val p.body st.val
      (encode ⟨kind p.transfer,output p.before⟩) := ⟨_,test,body⟩
  exact (Loop.Schedule.escape step (mismatch _ _)).effect ready

theorem match_label (j : Jump) (v : Option Scalar) :
    Loop.mode labels (encode ⟨kind j,v⟩) = .exit ∨
    Loop.mode labels (encode ⟨kind j,v⟩) = .again := by
  have mem : labels.args.contains name = true := by
    change [emptyLab,name].contains name = true
    rw [List.contains_cons,List.contains_cons,(T.beq_iff _ _).mpr rfl]
    rfl
  cases j with
  | stop =>
    left
    have hit : Loop.stop labels (result "break" (slot v) name) = true := mem
    change Loop.mode labels (result "break" (slot v) name) = _
    unfold Loop.mode
    rw [ite_eq_right (by intro bad; cases bad),ite_eq_left hit]
  | more => exact .inr (Loop.repeat_target labels name (slot v) mem)

theorem Nested.effect (p : Nested) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val (p.code labels Loop.plain) st.val
      (result "normal" (slot (output p.before))) := by
  have inner := p.pre_effect (st := st) (cx := cx) bridge hs hc
  have body := (Sequence.singleton_block inner).effect
  have test := Branch.literal_test (s := st) (c := cx) bridge hs hc false
  have ready : Loop.Ready st.val cx.val labels (Branch.literal false).val
      (Sequence.block [p.pre Loop.plain]) emptyRV :=
    ⟨⟨labels_source,test.source,body.source,labels_typed,test.expression,body.statement⟩,
     hs,st.property,hc,cx.property,.empty⟩
  have loop : Effect cfg st.val cx.val (p.post labels Loop.plain) st.val
      (result "normal" (slot (output p.before))) := by
    rw [← Posted.remember (kind p.transfer) (output p.before)]
    rcases match_label p.transfer (output p.before) with exit | resume
    · exact PostLoop.stopped ready body exit
    · exact PostLoop.once ready body resume test
  have label := Labeled.label key_ok loop
  rw [Labeled.if_miss (by rfl)] at label
  exact label

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
