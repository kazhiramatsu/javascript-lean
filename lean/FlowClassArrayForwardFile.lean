import FlowClassArrayForwardWrapper

/-! All phases share a single closure-dispatching VM. The wrapper,
    caller check, and trailing statements each receive the exact heap
    and log produced by their predecessor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)
open Flow.Callback.Entry (includeHeap Account Change)
open FrameComposition (MachineCode World)

def program (strict : Bool) (file : Script) : MachineCode Unit :=
  (includeHeap (FrameComposition.declare [] (file.before ++ file.after))).bind fun fs =>
  (FrameComposition.program strict fs file.before).bind fun _ =>
  (wrapper strict fs file.wrapper).bind fun v =>
  (includeHeap (consume v file.caller)).bind fun _ =>
    FrameComposition.program strict fs file.after

theorem exact_program (strict file) :
    Change (FrameComposition.run strict) initial (program strict file) (file.run strict) := by
  rw [program,Script.run]
  apply Account.thenDo (Account.localStep (FrameComposition.declare_eq [] initial _))
  rintro fs h
  apply Change.thenDo (FrameComposition.program_exact strict fs file.before h)
  intro start
  apply Account.thenDo (wrapper_exact strict fs file.wrapper start)
  intro v u
  apply Change.thenDo (Change.localStep (consume_effect v file.caller u))
  exact FrameComposition.program_exact strict fs file.after

def Trace (strict : Bool) (file : Script) (s t : World) : Prop :=
  Flow.VM.Trace (runtime strict).expand
    (Flow.VM.start (program strict file) s) (Flow.VM.start (.done ()) t)

theorem split {strict file log final} :
    Trace strict file ⟨initial,log⟩ final ↔
      ∃ fs h s v u events z,
        file.hoist = some (fs,h) ∧ FrameComposition.Trace strict fs file.before ⟨h,log⟩ s ∧
        Runs (runtime strict) (wrapper strict fs file.wrapper) s v ⟨u,events⟩ ∧
        Runs Flow.Linear.machine (consume v file.caller) u () z ∧
        FrameComposition.Trace strict fs file.after ⟨z,events⟩ final := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨fs,u,first,rest⟩
    obtain ⟨h,decl,rfl⟩ := Flow.Linear.Port.runs.mp first
    obtain ⟨⟨⟩,s,early,next⟩ := Runs.bind_iff.mp rest
    obtain ⟨v,⟨u,events⟩,called,more⟩ := Runs.bind_iff.mp next
    obtain ⟨⟨⟩,after,checked,last⟩ := Runs.bind_iff.mp more
    obtain ⟨z,recv,rfl⟩ := Flow.Linear.Port.runs.mp checked
    exact ⟨fs,h,s,v,u,events,z,(FrameComposition.declare_eq [] initial _).symm.trans decl,
      Flow.VM.execution_iff.mpr early,called,Flow.Linear.runs_iff.mpr recv,
      Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨fs,h,s,v,u,events,z,decl,early,called,checked,last⟩
    refine ⟨fs,⟨h,log⟩,Flow.Linear.Port.runs.mpr
      ⟨h,(FrameComposition.declare_eq [] initial _).trans decl,rfl⟩,?_⟩
    have accepted : Runs (runtime strict) (includeHeap (consume v file.caller))
        ⟨u,events⟩ () ⟨z,events⟩ :=
      Flow.Linear.Port.runs.mpr ⟨z,Flow.Linear.runs_iff.mp checked,rfl⟩
    exact (Flow.VM.execution_iff.mp early).bind
      (called.bind (accepted.bind (Flow.VM.execution_iff.mp last)))

theorem finished {strict file t} (log : Log) :
    (∃ seen, Trace strict file ⟨initial,log⟩ ⟨t,seen⟩) ↔ Finished strict file t :=
  ((exact_program strict file).trace log t).trans finish_iff

def Checked (strict : Bool) (file : Script) : Prop :=
  observed file = true ∧ ∃ final events, Trace strict file ⟨initial,[]⟩ ⟨final,events⟩

theorem checked_iff {strict file} : Checked strict file ↔ Completes strict file := by
  constructor
  · rintro ⟨used,final,evidence⟩
    exact ⟨used,final,(finished []).mp evidence⟩
  · rintro ⟨used,final,done⟩
    exact ⟨used,final,(finished []).mpr done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts file, LexedWith (FrameScan.lexCut a b) strict effective ts ∧
    parse ts = some file ∧ Checked strict file

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ForwardScripts.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,file,lexed,parsed,ran⟩
    exact ⟨a,b,ts,file,lexed,parsed,checked_iff.mp ran⟩
  · rintro ⟨a,b,ts,file,lexed,parsed,ran⟩
    exact ⟨a,b,ts,file,lexed,parsed,checked_iff.mpr ran⟩

end JsProof.Test262.ForwardScripts.ForwardFlow
