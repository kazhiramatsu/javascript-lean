import FlowClassBatches
import FlowTraceFile
import FlowGeneratorControlStatement

/-! Composition over generator driver commands. Appending a second driver
carries both the store and the suspended continuation across the split. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorControlComposition
open GeneratorControl (V Host Events Receipt End Request Exit)
open Flow (Runs Visits)
open Flow.Linear (Code Projection effect)
open GeneratorControl (Memory Observation Send Target Accepted)
open Flow.Linear (fetch insist)

abbrev Commands := List GeneratorControl.Command

def Driver (cs : Commands) (s : Frame) (es : Log) (t : Frame) :=
  Flow.VM.Trace expand (Flow.VM.start (Flow.Batches.compile compile cs) s)
    (Flow.VM.start (.done es) t)

variable {cs ds : Commands} {s t : Frame} {es : Log}

theorem driver_iff : Driver cs s es t ↔ GeneratorControl.Ran s cs (es,t) := by
  rw [Driver,Flow.VM.execution_iff]
  induction cs generalizing s es with
  | nil =>
    constructor
    · intro h; cases h; exact .done
    · intro h; cases h; exact .done
  | cons c cs ih =>
    rw [Flow.Batches.cons]
    constructor
    · rintro ⟨head,u,tail,step,rest,rfl⟩
      exact .more (step_iff.mp step) (ih.mp rest)
    · intro h
      cases h with
      | more step rest => exact ⟨_,_,_,step_iff.mpr step,ih.mpr rest,rfl⟩

theorem append : Driver (cs ++ ds) s es t ↔
    ∃ first u last, Driver cs s first u ∧ Driver ds u last t ∧ es = first ++ last :=
  Flow.Batches.trace_append

theorem unique {events : Log} {u : Frame}
    (left : Driver cs s es t) (right : Driver cs s events u) : es = events ∧ t = u :=
  Prod.mk.inj (GeneratorControl.Ran.unique (driver_iff.mp left) (driver_iff.mp right))

def Trace (p : GeneratorControl.Program) (out : GeneratorControl.Action) : Prop :=
  ∃ h, p.initial = some h ∧ Driver p.commands {memory := h} out.1 out.2 ∧
    GeneratorControl.observed out.1 = true

theorem trace_iff (p : GeneratorControl.Program) : (∃ out, Trace p out) ↔ p.Success := by
  constructor
  · rintro ⟨⟨es,t⟩,h,init,ran,ok⟩
    exact ⟨h,⟨es,t⟩,init,driver_iff.mp ran,ok⟩
  · rintro ⟨h,⟨es,t⟩,init,ran,ok⟩
    exact ⟨⟨es,t⟩,h,init,driver_iff.mpr ran,ok⟩

theorem check_iff (p : GeneratorControl.Program) : p.check = true ↔ ∃ out, Trace p out :=
  GeneratorControl.check_iff.trans (trace_iff p).symm

def Pass := TraceFile.Pass GeneratorControl.lexAll GeneratorControl.parse Trace

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ GeneratorControl.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,out,token,read,run⟩
    exact ⟨ts,p,token,read,(trace_iff p).mp ⟨out,run⟩⟩
  · rintro ⟨ts,p,token,read,run⟩
    obtain ⟨out,ok⟩ := (trace_iff p).mpr run
    exact ⟨ts,p,out,token,read,ok⟩

theorem pass {src header body : String} {ts : GeneratorControl.Tokens}
    {p : GeneratorControl.Program} (bind : src = header ++ body)
    (comment : headerOK header = true) (tokens : GeneratorControl.lexAll body = .ok ts)
    (read : GeneratorControl.parse ts = some p) (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens read (check_iff p) ok strict

end JsProof.Test262.GeneratorControlComposition
