import JSourceMutableSlot

/-! A completed body reaches the assignment even when it used continue. -/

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

variable {post : E .t_state} {b jump : Bool}

theorem Param.store_source (b : Bool) :
    Typed.Invariant.Source .t_expr (ForLoop.store GuardInput.key b) :=
  Local.assign_source (Local.identifier_source GuardInput.name) (ForLoop.constant_source b)

theorem Param.store_typed (b : Bool) : Has .t_expr (ForLoop.store GuardInput.key b) := by
  have ty := (F.expr_assign_3 GuardInput.expr F.None_0 (ForLoop.constant b)).property
  rw [Local.assign_eq (lhs := GuardInput.expr) (rhs := ForLoop.constant b)
    (Local.identifier_source GuardInput.name).clean (ForLoop.constant_source b).clean] at ty
  exact ty

def Param.set (b : Bool) : E .t_expr := ⟨_,Param.store_typed b⟩
def Param.update (b : Bool) := F.Some_1 (Param.set b)
def Param.loop (jump b : Bool) :=
  F.stat_for_5 labels F.None_0 GuardInput.cond (Param.update b) (ParsedFor.block jump)

theorem Param.change (b : Bool) : Typed.Invariant.Source (.opt .t_expr) (Param.update b).val := by
  rw [Param.update,ForLoop.some_value (Param.store_source b).clean]
  exact .some (Param.store_source b)

theorem Param.source (jump b : Bool) : Typed.Invariant.Source .t_stat (Param.loop jump b).val := by
  have h := ParsedFor.body_effect {} initial_typed_state
    (initial_typed_context (b:=Branch.bit true) (v:=true) rfl) jump
  have test : Typed.Invariant.Source .t_expr GuardInput.expr.val :=
    Local.identifier_source GuardInput.name
  have src : Typed.Invariant.Source (.opt .t_expr) GuardInput.cond.val := by
    rw [GuardInput.cond,ForLoop.some_value test.clean]
    exact .some test
  exact Spin.loop_source (labs:=labels) (p:=ParsedFor.block jump) Loop.plain_source
    src (Param.change b) h.source

theorem Param.turn (slot : Param.Slot st cx v) (on : Flow.truth v = true)
    (put : ForLoop.SetBit cfg st cx Param.key b post) (jump : Bool) :
    Spin.Turn cfg cx labels GuardInput.cond (Param.update b) (ParsedFor.block jump)
      st F.resvalue_empty_0 post F.resvalue_empty_0 := by
  have read := GuardInput.read (slot.read cfg)
  rw [on] at read
  exact Spin.effect (labs:=labels) (p:=ParsedFor.block jump) Loop.plain_source.clean
    Spin.empty_clean Spin.empty_clean (.holds read)
    (ParsedFor.body_effect cfg read.state read.context jump)
    (by cases jump <;> rfl) (by cases jump; exact .inl rfl; exact .inr rfl) (.executed put.assignment)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.store_source
#print axioms JsProof.JSCert.Source.Param.store_typed
#print axioms JsProof.JSCert.Source.Param.change
#print axioms JsProof.JSCert.Source.Param.source
#print axioms JsProof.JSCert.Source.Param.turn
