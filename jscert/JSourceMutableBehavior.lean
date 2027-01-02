import JSourceMutableUpdate

/-! A false update terminates after at most one round. A true update preserves a truthy invariant. -/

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

def Param.after (v : Flow.Val) := if Flow.truth v then Flow.flag false else v

theorem Param.body_ok (jump : Bool) : (ParsedFor.block jump).val.ok = true :=
  (ParsedFor.body_effect {} initial_typed_state
    (initial_typed_context (b:=Branch.bit true) (v:=true) rfl) jump).source.clean

theorem Param.exit (slot : Param.Slot st cx v) (cfg : Input)
    (off : Flow.truth v = false) (jump b : Bool) :
    Switch.Exact cfg st cx
      (F.stat_for_2_5 labels F.resvalue_empty_0 GuardInput.cond (Param.update b) (ParsedFor.block jump))
      (ForLoop.Reference.consumed st) := by
  have read := GuardInput.read (slot.read cfg)
  rw [off] at read
  exact ForLoop.off (test:=GuardInput.expr) Loop.plain_source.clean
    (Param.change b).clean (Param.body_ok jump) read (ForLoop.Reference.regular read.state)

theorem Param.enter (jump b : Bool)
    (rest : Switch.Exact cfg st cx
      (F.stat_for_2_5 labels F.resvalue_empty_0 GuardInput.cond (Param.update b) (ParsedFor.block jump))
      (ForLoop.Reference.consumed post)) :
    Switch.Exact cfg st cx (Param.loop jump b) (ForLoop.Reference.consumed post) :=
  ForLoop.begin_empty Loop.plain_source.clean
    (ForLoop.some_clean (Local.identifier_source GuardInput.name).clean)
    (Param.change b).clean (Param.body_ok jump) rest

theorem Param.reset (slot : Param.Slot st cx v) (cfg : Input) (jump : Bool) :
    ∃ t, Param.Slot t cx (Param.after v) ∧ Later st.val t.val ∧
      Switch.Exact cfg st cx (Param.loop jump false) (ForLoop.Reference.consumed t) := by
  unfold Param.after
  cases bit : Flow.truth v with
  | false =>
    exact ⟨st,slot,.refl _,Param.enter jump false (Param.exit slot cfg bit jump false)⟩
  | true =>
    obtain ⟨t,set,next⟩ := slot.write cfg false
    exact ⟨t,next,set.assignment.frame,Param.enter jump false
      ((Param.turn slot bit set jump).prepend (Param.exit next cfg rfl jump false))⟩

theorem Param.infinite (slot : Param.Slot st cx v) (on : Flow.truth v = true)
    (cfg : Input) (jump : Bool) :
    Spin.Infinite cfg cx labels GuardInput.cond (Param.update true) (ParsedFor.block jump)
      st F.resvalue_empty_0 := by
  let inv := fun t saved => saved = F.resvalue_empty_0 ∧
    ∃ value, Param.Slot t cx value ∧ Flow.truth value = true
  have closed : Spin.Recurrent cfg cx labels GuardInput.cond (Param.update true)
      (ParsedFor.block jump) inv := by
    rintro s _ ⟨rfl,w,here,bit⟩
    obtain ⟨t,set,next⟩ := here.write cfg true
    exact ⟨t,_,Param.turn here bit set jump,rfl,_,next,rfl⟩
  exact closed.infinite ⟨rfl,_,slot,on⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.body_ok
#print axioms JsProof.JSCert.Source.Param.exit
#print axioms JsProof.JSCert.Source.Param.enter
#print axioms JsProof.JSCert.Source.Param.reset
#print axioms JsProof.JSCert.Source.Param.infinite
