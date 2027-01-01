import JPreservationBridgePostSyntax

/-!
The ES5 if propagates the transfer unchanged. The surrounding statement
list can fill an empty payload from a previous expression. There is no
undefined insertion until an explicit JSCert rule requires it.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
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

theorem Jump.effect (j : Jump) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val j.term st.val (encode ⟨j.kind,none⟩) := by
  cases j with
  | stop => exact exit_effect (st := st) (cx := cx) bridge hs hc
  | more => exact Loop.continue_statement (st := st) (cx := cx) bridge hs hc

theorem fill_result (k : Exit) (prior next : Option Scalar) :
    Sequence.fill (slot prior) (encode ⟨k,next⟩) = encode ⟨k,next.or prior⟩ := by
  rw [← update]
  cases next <;> rfl

theorem Jump.inside (j : Jump) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (xs : Arm) :
    Effect cfg st.val cx.val (j.branch xs) st.val (encode ⟨j.kind,output xs⟩) := by
  have head := arm_plan (st := st) (cx := cx) bridge hs hc xs
  have endStep := head.next (saved xs _) (j.effect (st := st) (cx := cx) bridge hs hc)
  rw [fill_result] at endStep
  exact endStep.asBlock.effect

theorem Transfer.effect (p : Transfer) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val p.term st.val (encode ⟨p.jump.kind,p.old⟩) := by
  cases p with
  | direct j => exact j.effect (st := st) (cx := cx) bridge hs hc
  | conditional side a j =>
    have taken := j.inside (st := st) (cx := cx) bridge hs hc a
    have test := Branch.literal_test (s := st) (c := cx) bridge hs hc side.test
    cases side with
    | positive other =>
      cases other with
      | none => exact Branch.compose test (.positive taken .none Branch.absent_stat)
      | some b =>
        have unused := arm_effect (st := st) (cx := cx) bridge hs hc b
        exact Branch.compose test (.positive taken (.some unused.source)
          (Branch.optional unused.source unused.statement))
    | negative other =>
      have unused := arm_effect (st := st) (cx := cx) bridge hs hc other
      exact Branch.compose test (.negative unused.source unused.statement taken)

theorem Body.effect (p : Body) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val p.term st.val (encode ⟨p.kind,p.old⟩) := by
  cases p with
  | normal a => exact arm_effect (st := st) (cx := cx) bridge hs hc a
  | interrupt a j b =>
    have front := arm_plan (st := st) (cx := cx) bridge hs hc a
    have exit := front.next (saved a _) (j.effect (st := st) (cx := cx) bridge hs hc)
    rw [fill_result] at exit
    have tail := arm_plan (st := st) (cx := cx) bridge hs hc b
    have abrupt : Sequence.Abrupt (encode ⟨j.jump.kind,j.old.or (output a)⟩) := by
      intro normal
      have bad : j.jump.kind = .normal := (is_normal _).mp normal
      cases e : j.jump <;> rw [e] at bad <;> contradiction
    exact (exit.skip abrupt tail.each).asBlock.effect

theorem remember (k : Exit) (saved : Option Scalar) :
    Loop.update emptyRV (encode ⟨k,saved⟩) = slot saved := by
  rw [Loop.update,slot_value]
  cases saved <;> rfl

theorem Body.terminate (p : Body) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Effect cfg st.val cx.val (p.loop Loop.plain) st.val (result "normal" (slot p.old)) := by
  have test := Branch.literal_test (s := st) (c := cx) bridge hs hc false
  have body := p.effect (st := st) (cx := cx) bridge hs hc
  have ready := Loop.literal_ready test body.source body.statement
  have ok : Loop.mode Loop.plain (encode ⟨p.kind,p.old⟩) = .again ∨
      Loop.mode Loop.plain (encode ⟨p.kind,p.old⟩) = .exit := by
    cases p with
    | normal => exact .inl rfl
    | interrupt a j b =>
      simp only [kind]
      cases j.jump
      · exact .inr rfl
      · exact .inl rfl
  rw [← remember p.kind p.old]
  rcases ok with resume | leave
  · exact PostLoop.once ready body resume test
  · exact PostLoop.stopped ready body leave

theorem Trial.plan (p : Trial) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Plan cfg st cx (terms p.prior ++ [p.body.loop Loop.plain]) st.val (result "normal" (slot p.old)) := by
  have front := arm_plan (st := st) (cx := cx) bridge hs hc p.prior
  have body := p.body.terminate (st := st) (cx := cx) bridge hs hc
  have all := front.next (saved p.prior _) body
  rw [show result "normal" (slot p.old) = Sequence.fill (slot (output p.prior))
    (result "normal" (slot p.body.old)) from (fill_result .normal (output p.prior) p.body.old).symm]
  exact all

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
