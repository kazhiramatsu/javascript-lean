import JSourceDefaultCallFrame

/-!
Compose the frame across the same statement sequence as Param.append.
Uniqueness of the program completion transfers it to arbitrary calls.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.DefaultCall
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal atom_clean)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st ready after : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {seen : E .t_out} {fn : E .t_object_loc} {scope : E (.seq .t_env_loc)}
  {args : E (.seq .t_value)} {recv : E .t_value} {vs : List Flow.Val}
  {cmds : List Param.Command} {source : E .t_string} {src : String} {v : Flow.Val}
  {x r w s : T}
  {caller : Ctx} {n : Nat} {lex : Local.Path} {fresh mid post : St}
  {u t d l : T} {xs : List T}

theorem command {recorded : T} {prior : List T}
    (entry : Sequence.Block cfg s cx.val prior st.val (Concrete.result "normal" recorded))
    (saved : Sequence.Saved st.val recorded) (slot : Param.Slot st cx v)
    (first : (cx.val.atN 0).args = l :: xs) (cmd : Param.Command) :
    ∃ t fresh, Param.Slot t cx (Param.value cmd v) ∧ Sequence.Saved t.val fresh ∧
      Frame st.val t.val l ∧ Sequence.Block cfg s cx.val (prior ++ [Param.tree cmd]) t.val
        (Concrete.result "normal" fresh) := by
  cases cmd with
  | write bit =>
    obtain ⟨t,set,next,frame⟩ := write slot first cfg bit
    have block := entry.then_do saved set.assignment.statement
    rw [Sequence.unchanged set.assignment.result] at block
    exact ⟨t,_,next,.inr set.assignment.result,frame,block⟩
  | reset skip =>
    obtain ⟨t,next,frame,eff⟩ := reset slot first cfg skip
    have block := entry.then_do saved eff
    have kept := saved.later eff.frame
    rw [Sequence.filled kept] at block
    exact ⟨t,_,next,kept,frame,block⟩

theorem commands {recorded : T} {prior : List T}
    (entry : Sequence.Block cfg s cx.val prior st.val (Concrete.result "normal" recorded))
    (saved : Sequence.Saved st.val recorded) (slot : Param.Slot st cx v)
    (first : (cx.val.atN 0).args = l :: xs) (cmds : List Param.Command) :
    ∃ t, Param.Slot t cx (Param.compute cmds v) ∧ Frame st.val t.val l ∧
      Sequence.Block cfg s cx.val (prior ++ Param.body cmds) t.val
        (Concrete.result "return" (.val (Param.compute cmds v))) := by
  induction cmds generalizing prior recorded st v with
  | nil =>
    have direct := entry.then_do saved (Param.finish slot cfg)
    rw [Sequence.unchanged (slot.read cfg).result] at direct
    exact ⟨st,slot,Frame.refl _ _,direct⟩
  | cons cmd rest ih =>
    obtain ⟨_,_,next,fresh,change,body⟩ := command entry saved slot first cmd
    obtain ⟨t,last,frame,block⟩ := ih body fresh next
    rw [List.append_assoc] at block
    exact ⟨t,last,change.trans frame,block⟩

theorem frame (complete : Binding.Complete cfg ready cx cmds vs after)
    (slot : Param.Slot ready cx (GuardInput.actual vs)) (first : (cx.val.atN 0).args = l :: xs) :
    Frame ready.val after.val l := by
  have start := Sequence.Block.empty cfg ready cx (slot.read cfg).state slot.context
  obtain ⟨t,last,frame,block⟩ := commands start (.inl rfl) slot first cmds
  rw [List.nil_append,Param.normal] at block
  rw [Param.normal] at last
  have other : Binding.Complete cfg ready cx cmds vs t := ⟨last,block⟩
  obtain ⟨out,run⟩ := other.program
  have eq := (Param.inject.mp ((other.exec.mp run).symm.trans (complete.exec.mp run))).1
  exact eq ▸ frame

theorem body_frame
    (entry : Entering.Entry cfg st fn scope recv cmds source vs n lex fresh cx mid post ready)
    (complete : Binding.Complete cfg ready cx cmds vs after) :
    Frame ready.val after.val (index n) := by
  obtain ⟨_,first⟩ := entry.binding.initial.lexical
  exact frame complete entry.binding.frame first

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.command
#print axioms JsProof.JSCert.Source.DefaultCall.commands
#print axioms JsProof.JSCert.Source.DefaultCall.frame
#print axioms JsProof.JSCert.Source.DefaultCall.body_frame
