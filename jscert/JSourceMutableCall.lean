import JSourceMutableMachine

/-! Invoke the exported function and restore the complete calling world. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

variable {m : Flow.Module} {v : Flow.Val} {s : Flow.World} {jump b : Bool}

def Param.program (cmds : List Param.Command) : Flow.Module :=
  [⟨"run",["x"],true,Param.instructions cmds⟩]

theorem Param.calling (cmds : List Param.Command) (args : List Flow.Val) (s : Flow.World) :
    let m := Param.program cmds
    Flow.Runs (system m) (call m "run" args) s
      (.ok (Param.compute cmds (GuardInput.actual args))) s := by
  intro m
  let base : Flow.World := {s with receiver := .undef}
  have run := Param.exec_all m base (GuardInput.actual args) cmds
  have body : Flow.Runs (system m) (Act.finishCall (execList m (Param.instructions cmds)))
      (Param.state base (GuardInput.actual args)) (.ok (Param.compute cmds (GuardInput.actual args)))
      (Param.state base (Param.compute cmds (GuardInput.actual args))) :=
    Flow.Runs.bind_iff.mpr ⟨_,_,run,.done⟩
  refine .request trivial ?_ .done
  change Flow.Runs _ (Act.enter (Env.params ["x"] args) .undef
    (Act.finishCall (execList m (Param.instructions cmds)))) _ _ _
  let answer := Param.compute cmds (GuardInput.actual args)
  refine .read (.write (Flow.Runs.bind_iff.mpr ⟨.ok answer,Param.state base answer,?_,?_⟩))
  · cases args <;> exact body
  · exact .read (.write .done)

theorem Param.call_iff (cmds : List Param.Command) (args : List Flow.Val) (s t : Flow.World)
    (out : Reply) :
    let m := Param.program cmds
    Flow.Runs (system m) (call m "run" args) s out t ↔
      out = .ok (Param.compute cmds (GuardInput.actual args)) ∧ t = s := by
  intro m
  have ran := Param.calling cmds args s
  exact ⟨fun h => h.deterministic ran,fun eq => by rw [eq.1,eq.2]; exact ran⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.calling
#print axioms JsProof.JSCert.Source.Param.call_iff
