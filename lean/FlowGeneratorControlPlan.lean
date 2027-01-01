import FlowLinearPort
import Test262GeneratorControlFlow

/-! Lower a structured generator flow to the shared request machine.
Suspension returns the actual resumable continuation as data. The
continuation never runs until a later generator request supplies its
completion. The outer store keeps its frame around each host effect. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorControlComposition
open GeneratorControl (V Host Events Receipt End Request Exit)
open Flow (Runs Visits)
open Flow.Linear (Code Projection effect)

variable {S W χ : Type}

abbrev Body := GeneratorControl.Flow

def lower (l : Projection S W) : Body χ → Flow.Plan W χ V (Receipt χ S)
  | .stop r => .read fun w => .done ⟨.stopped r,l.view w,[]⟩
  | .pause v k => .read fun w => .done ⟨.suspended v k,l.view w,[]⟩
  | .perform op k => .request op fun v =>
    (lower l (k v)).bind fun out => .done (out.before op v)

def Fits (host : Host χ S) (ops : χ → Code S V) : Prop :=
  ∀ op h, effect (ops op) h = host h op

variable {host : Host χ S} {ops : χ → Code S V} {l : Projection S W} {body : Body χ}
  {s : S} {w z : W} {r : Receipt χ S}

def engine (l : Projection S W) (ops : χ → Code S V) :=
  Flow.plain (Flow.Linear.Port.expand l ops)

theorem Fits.sound (fit : Fits host ops) (run : Runs (engine l ops) (lower l body) w r z) :
    GeneratorControl.Trace host body (l.view w) r ∧ z = l.put w r.state := by
  induction body generalizing w r with
  | stop =>
    rw [lower,Runs.read_iff] at run
    cases run; exact ⟨.stop,(l.put_read _).symm⟩
  | pause =>
    rw [lower,Runs.read_iff] at run
    cases run; exact ⟨.pause,(l.put_read _).symm⟩
  | perform op k ih =>
    rw [lower,Runs.request_iff] at run
    obtain ⟨_,v,u,head,tail⟩ := run
    obtain ⟨t,ok,rfl⟩ := Flow.Linear.Port.runs.mp head
    obtain ⟨out,mid,rest,last⟩ := Runs.bind_iff.mp tail
    cases last
    obtain ⟨more,eq⟩ := ih v rest
    rw [l.read_put] at more
    rw [fit] at ok
    rw [l.last] at eq
    exact ⟨.step ok more,eq⟩

theorem Fits.complete (fit : Fits host ops) (tr : GeneratorControl.Trace host body s r)
    (entry : l.view w = s) :
    Runs (engine l ops) (lower l body) w r (l.put w r.state) := by
  induction tr generalizing w with
  | stop | pause =>
    rw [lower,Runs.read_iff,Runs.done_iff]
    exact ⟨by rw [entry],by rw [← entry]; exact (l.put_read _).symm⟩
  | @step h op v t out k head _ ih =>
    rw [lower,Runs.request_iff]
    refine ⟨trivial,v,l.put w t,Flow.Linear.Port.runs.mpr ⟨t,?_,rfl⟩,?_⟩
    · rw [fit,entry]; exact head
    · have rest := ih (l.read_put w t)
      rw [l.last] at rest
      exact Runs.bind_iff.mpr ⟨_,_,rest,.done⟩

theorem Fits.runs (fit : Fits host ops) :
    Runs (engine l ops) (lower l body) w r z ↔
      GeneratorControl.Trace host body (l.view w) r ∧ z = l.put w r.state := by
  refine ⟨fit.sound,?_⟩
  rintro ⟨tr,rfl⟩
  exact fit.complete tr rfl

def Segment (l : Projection S W) (ops : χ → Code S V) (body : Body χ)
    (w : W) (r : Receipt χ S) :=
  Flow.VM.Trace (Flow.Linear.Port.expand l ops) (Flow.VM.start (lower l body) w)
    (Flow.VM.start (.done r) (l.put w r.state))

theorem Fits.segment (fit : Fits host ops) :
    Segment l ops body w r ↔ GeneratorControl.Trace host body (l.view w) r := by
  rw [Segment,Flow.VM.execution_iff]
  exact fit.runs.trans (and_iff_left rfl)

end JsProof.Test262.GeneratorControlComposition
