import JSourceMutableEffects

/-! Concatenate any number of assignments and reset loops, then return the resulting parameter. -/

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

inductive Param.Command where
  | write (b : Bool)
  | reset (jump : Bool)

def Param.value : Param.Command → Flow.Val → Flow.Val
  | .write bit, _ => Flow.flag bit
  | .reset _, x => Param.after x

def Param.compute : List Param.Command → Flow.Val → Flow.Val
  | [], x => x
  | cmd :: more, x => Param.compute more (Param.value cmd x)

def Param.tree : Param.Command → T
  | .write bit => Local.asStatement (ForLoop.store GuardInput.key bit)
  | .reset skip => (Param.loop skip false).val

def Param.body (cmds : List Param.Command) :=
  cmds.map Param.tree ++ [Param.ret.val]

theorem Param.extend {s recorded : T} {prior : List T}
    (entry : Sequence.Block cfg s cx.val prior st.val (Concrete.result "normal" recorded))
    (saved : Sequence.Saved st.val recorded) (slot : Param.Slot st cx v) (cmd : Param.Command) :
    ∃ t fresh, Param.Slot t cx (Param.value cmd v) ∧ Sequence.Saved t.val fresh ∧
      Sequence.Block cfg s cx.val (prior ++ [Param.tree cmd]) t.val
        (Concrete.result "normal" fresh) := by
  cases cmd with
  | write bit =>
    obtain ⟨t,set,next⟩ := slot.write cfg bit
    have block := entry.then_do saved set.assignment.statement
    rw [Sequence.unchanged set.assignment.result] at block
    exact ⟨t,_,next,.inr set.assignment.result,block⟩
  | reset skip =>
    obtain ⟨t,next,eff⟩ := Param.reset_effect slot cfg skip
    have block := entry.then_do saved eff
    have kept := saved.later eff.frame
    rw [Sequence.filled kept] at block
    exact ⟨t,_,next,kept,block⟩

theorem Param.append {s recorded : T} {prior : List T}
    (entry : Sequence.Block cfg s cx.val prior st.val (Concrete.result "normal" recorded))
    (saved : Sequence.Saved st.val recorded) (slot : Param.Slot st cx v) (cmds : List Param.Command) :
    ∃ t, Param.Slot t cx (Param.compute cmds v) ∧
      Sequence.Block cfg s cx.val (prior ++ Param.body cmds) t.val
        (Concrete.result "return" (.val (Param.compute cmds v))) := by
  induction cmds generalizing prior recorded st v with
  | nil =>
    have statement := Param.finish slot cfg
    have block := entry.then_do saved statement
    have read := slot.read cfg
    rw [Sequence.unchanged read.result] at block
    exact ⟨_,slot,block⟩
  | cons cmd rest ih =>
    obtain ⟨_,_,next,fresh,body⟩ := Param.extend entry saved slot cmd
    obtain ⟨t,last,block⟩ := ih body fresh next
    rw [List.append_assoc] at block
    exact ⟨t,last,block⟩

theorem Param.block (slot : Param.Slot st cx v) (cfg : Input) (cmds : List Param.Command) :
    ∃ t, Param.Slot t cx (Param.compute cmds v) ∧
      Sequence.Block cfg st.val cx.val (Param.body cmds) t.val
        (Concrete.result "return" (.val (Param.compute cmds v))) := by
  have start := Sequence.Block.empty cfg st cx (GuardInput.read (slot.read cfg)).state slot.context
  simpa only [List.nil_append] using Param.append start (.inl rfl) slot cmds

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.extend
#print axioms JsProof.JSCert.Source.Param.append
#print axioms JsProof.JSCert.Source.Param.block
