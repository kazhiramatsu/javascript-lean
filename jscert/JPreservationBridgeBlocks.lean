import JPreservationBridgeModern

/-! ES5 statement-list execution, preserving the distinction between an
    empty list and a sequence whose last expression has a value. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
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
open Sequence (Saved)
open Series (Plan)

variable {cfg : Input} {st : St} {cx : Ctx} {n : Nat}


theorem saved (xs : Arm) (s : T) : Saved s (slot (output xs)) := by
  induction xs with
  | nil => exact .inl rfl
  | cons a xs ih =>
    rw [output]
    cases e : output xs with
    | none => exact .inr (.primitive a.literal.value)
    | some _ => rw [e] at ih; exact ih

theorem next_value (prior : Constant) (xs : Arm) :
    Sequence.fill (scalar prior.value) (result "normal" (slot (output xs))) =
      result "normal" (slot (output (prior :: xs))) := by
  rw [output]
  cases output xs <;> rfl

theorem arm_plan (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (xs : Arm) :
    Plan cfg st cx (terms xs) st.val (result "normal" (slot (output xs))) := by
  induction xs with
  | nil => exact .begin hs hc
  | cons a xs ih =>
    have eff := Series.literal_normal (st := st) (cx := cx) bridge a.literal hs hc
    have front := Plan.first (st := st) (cx := cx) eff
    have all := front.append (.inr (.primitive a.literal.value)) ih
    rw [next_value a xs] at all
    exact all

theorem arm_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (xs : Arm) :
    Effect cfg st.val cx.val (block xs) st.val (result "normal" (slot (output xs))) :=
  (arm_plan (st := st) (cx := cx) bridge hs hc xs).asBlock.effect

theorem exit_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val exit st.val (result "break") := by
  let stmt := F.stat_break_1 ⟨emptyLab,.nullary⟩
  have raw : stmt.val = exit := node_eq r907 (single_ok (Source.clean .emptyLabel))
  rw [← raw]
  apply segment (s := st) (c := cx) (p := stmt) bridge hs hc _ _ st.property
  · rw [raw]
    exact .node rfl (.group28 .stat_break_1) r907 (.args .emptyLabel .noArgs)
  · rw [raw]
    exact .stopped (.inl rfl)

theorem break_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (xs : Arm) :
    Effect cfg st.val cx.val (Sequence.block (terms xs ++ [exit]))
      st.val (result "break" (slot (output xs))) := by
  have prior := arm_plan (st := st) (cx := cx) bridge hs hc xs
  have leaves := prior.next (saved xs _) (exit_effect (st := st) (cx := cx) bridge hs hc)
  rw [Sequence.filled (saved xs st.val)] at leaves
  exact leaves.asBlock.effect

theorem choice_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val)
    (b : Bool) (xs : Arm) (alt : Option Arm) :
    let p := Construct.choice b xs alt
    Effect cfg st.val cx.val p.code st.val (result "normal" (slot p.payload)) := by
  have test := Branch.literal_test (s := st) (c := cx) bridge hs hc b
  have first := arm_effect (st := st) (cx := cx) bridge hs hc xs
  cases alt with
  | none =>
    cases b
    · exact Branch.compose test (.skip first.source first.statement)
    · exact Branch.compose test (.positive first .none Branch.absent_stat)
  | some other =>
    have second := arm_effect (st := st) (cx := cx) bridge hs hc other
    cases b
    · exact Branch.compose test (.negative first.source first.statement second)
    · exact Branch.compose test (.positive first (.some second.source)
        (Branch.optional second.source second.statement))

theorem stop_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (xs : Arm) :
    let p := Construct.stop xs
    Effect cfg st.val cx.val p.code st.val (result "normal" (slot p.payload)) := by
  have test := Branch.literal_test (s := st) (c := cx) bridge hs hc true
  have body := break_effect (st := st) (cx := cx) bridge hs hc xs
  have ready := Loop.literal_ready test body.source body.statement
  have step : Loop.Iteration cfg st.val cx.val (Branch.literal true).val
      (Sequence.block (terms xs ++ [exit])) st.val (result "break" (slot (output xs))) :=
    ⟨_,test,body⟩
  have finish : Loop.mode Loop.plain (result "break" (slot (output xs))) = .exit := rfl
  have run := (Loop.Schedule.finish step finish).effect ready
  have same : Loop.update emptyRV (result "break" (slot (output xs))) = slot (output xs) := by
    cases output xs <;> rfl
  rw [same] at run
  exact run

end JsProof.JSCert.Typed.Invariant.Script.Comparison
