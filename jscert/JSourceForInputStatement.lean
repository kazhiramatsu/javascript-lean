import JSourceForInputCell
import JPreservationLocalTest

/-! The identifier test chooses exactly one of immediate normal completion or a productive trace. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

def GuardInput.expr : E .t_expr := ⟨_,Local.identifier_typed GuardInput.name⟩
def GuardInput.cond := F.Some_1 GuardInput.expr
def GuardInput.statement (jump : Bool) :=
  F.stat_for_5 labels F.None_0 GuardInput.cond F.None_0 (ParsedFor.block jump)

theorem GuardInput.truth (live : Typed.Invariant.Value st.val (.val v)) :
    Branch.truth (.val v) = Flow.truth v := by
  cases v with
  | primitive => rfl
  | object => rfl
  | symbol =>
    cases live with
    | primitive h => cases h

theorem GuardInput.read (bound : GuardInput.Bound cfg st cx v) :
    Branch.Test cfg st.val cx.val GuardInput.expr.val st.val (Flow.truth v) := by
  unfold GuardInput.Bound at bound
  rw [← GuardInput.truth (st:=st) bound.result]
  exact bound.test (execution_projects cfg)

theorem GuardInput.finite (bound : GuardInput.Bound cfg st cx v)
    (off : Flow.truth v = false) (jump : Bool) :
    Switch.Exact cfg st cx (GuardInput.statement jump) (ForLoop.Reference.consumed st) := by
  have read := GuardInput.read bound
  rw [off] at read
  have hp := (ParsedFor.body_effect cfg (st:=st) (cx:=cx) read.state read.context jump).source.clean
  exact ForLoop.begin_empty (labs:=labels) Loop.plain_source.clean
    (ForLoop.some_clean read.source.clean) ForLoop.no_init_clean hp
    (ForLoop.off (test:=GuardInput.expr) Loop.plain_source.clean ForLoop.no_init_clean hp read
      (ForLoop.Reference.regular read.state))

theorem GuardInput.turn (bound : GuardInput.Bound cfg st cx v)
    (on : Flow.truth v = true) (jump : Bool) :
    Spin.Turn cfg cx labels GuardInput.cond F.None_0 (ParsedFor.block jump)
      st F.resvalue_empty_0 st F.resvalue_empty_0 := by
  have read := GuardInput.read bound
  rw [on] at read
  exact Spin.effect (labs:=labels) (p:=ParsedFor.block jump) Loop.plain_source.clean
    Spin.empty_clean Spin.empty_clean (.holds read)
    (ParsedFor.body_effect cfg read.state read.context jump)
    (by cases jump <;> rfl) (by cases jump; exact .inl rfl; exact .inr rfl) .omitted

theorem GuardInput.statement_iff (bound : GuardInput.Bound cfg st cx v)
    (jump : Bool) (o : E .t_out) :
    Execution.Derives cfg (.stat st cx (GuardInput.statement jump) o) ↔
      Flow.truth v = false ∧ o = ForLoop.Reference.consumed st := by
  cases bit : Flow.truth v with
  | false =>
    exact (GuardInput.finite bound bit jump).iff.trans
      ⟨fun eq => ⟨rfl,eq⟩,fun h => h.2⟩
  | true =>
    exact iff_of_false ((GuardInput.turn bound bit jump).fixed.no_statement o)
      (fun h => by cases h.1)

theorem GuardInput.loops_iff (bound : GuardInput.Bound cfg st cx v) (jump : Bool) :
    Spin.Infinite cfg cx labels GuardInput.cond F.None_0 (ParsedFor.block jump)
      st F.resvalue_empty_0 ↔ Flow.truth v = true := by
  constructor
  · intro loops
    cases bit : Flow.truth v with
    | false => exact False.elim (loops.no_statement _ (GuardInput.finite bound bit jump).run)
    | true => rfl
  · intro on
    exact (GuardInput.turn bound on jump).fixed

theorem GuardInput.source_term (jump : Bool) :
    Typed.Invariant.Source .t_stat (GuardInput.statement jump).val := by
  have h := ParsedFor.body_effect {} initial_typed_state
    (initial_typed_context (b:=Branch.bit true) (v:=true) rfl) jump
  have input : Typed.Invariant.Source .t_expr GuardInput.expr.val :=
    Local.identifier_source GuardInput.name
  have src : Typed.Invariant.Source (.opt .t_expr) GuardInput.cond.val := by
    rw [GuardInput.cond,ForLoop.some_value input.clean]
    exact .some input
  exact Spin.loop_source (labs:=labels) (p:=ParsedFor.block jump) Loop.plain_source
    src (ForLoop.no_init.symm ▸ .none) h.source

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.GuardInput.truth
#print axioms JsProof.JSCert.Source.GuardInput.read
#print axioms JsProof.JSCert.Source.GuardInput.finite
#print axioms JsProof.JSCert.Source.GuardInput.turn
#print axioms JsProof.JSCert.Source.GuardInput.statement_iff
#print axioms JsProof.JSCert.Source.GuardInput.loops_iff
#print axioms JsProof.JSCert.Source.GuardInput.source_term
