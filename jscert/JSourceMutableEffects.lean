import JSourceMutableReturn
import JPreservationSequenceCompose

/-! Local writes, loops and a return all expose exact statement effects. -/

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

def Param.ret := F.stat_return_1 (F.Some_1 GuardInput.expr)

theorem Param.code :
    Param.ret.val = .node "stat_return" [present (Local.identifier GuardInput.key)] := by
  have ok := (Local.identifier_source GuardInput.name).clean
  rw [Param.ret,show (F.stat_return_1 (F.Some_1 GuardInput.expr)).val =
      .node "stat_return" [(F.Some_1 GuardInput.expr).val] from
        node_eq r936 (single_ok (ForLoop.some_clean ok)),ForLoop.some_value ok]
  rfl

theorem Param.finish (slot : Param.Slot st cx v) (cfg : Input) :
    Effect cfg st.val cx.val Param.ret.val st.val (Concrete.result "return" (.val v)) := by
  have read : Local.Evaluation cfg st cx (Local.identifier GuardInput.key) st (.val v) := slot.read cfg
  have src : Typed.Invariant.Source .t_stat Param.ret.val := by
    rw [Param.code]
    exact .node rfl (.group29 .stat_return_1) r936 (.args (.some read.source) .noArgs)
  have witness : Execution.Derives cfg
      (.stat st cx Param.ret (F.out_ter_2 st (F.res_return_1 read.data))) :=
    .red_stat_return_some _ _ _ _ _ read.run (.red_stat_return_1 _ _ _ _)
  have value := Param.return_force read witness Param.code
  have unique : Switch.Exact cfg st cx Param.ret (F.out_ter_2 st (F.res_return_1 read.data)) :=
    ⟨witness,fun run => Subtype.ext ((Param.return_force read run Param.code).trans value.symm)⟩
  exact Local.effect read.state slot.context src unique read.final read.frame
    (.returned read.result) value

theorem Param.reset_effect (slot : Param.Slot st cx v) (cfg : Input) (jump : Bool) :
    ∃ t, Param.Slot t cx (Param.after v) ∧
      Effect cfg st.val cx.val (Param.loop jump false).val t.val (Concrete.result "normal") := by
  obtain ⟨t,next,later,ran⟩ := Param.reset slot cfg jump
  have state := (GuardInput.read (slot.read cfg)).state
  have final := (GuardInput.read (next.read cfg)).state
  have report := ForLoop.Reference.regular final
  unfold Switch.Regular at report
  rw [Switch.empty_val] at report
  exact ⟨_,next,Local.effect state slot.context (Param.source jump false) ran
    final later report.result report.actual⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.code
#print axioms JsProof.JSCert.Source.Param.finish
#print axioms JsProof.JSCert.Source.Param.reset_effect
