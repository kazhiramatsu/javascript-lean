import FlowAsyncEdgePromise
import Test262PromiseSpecSource

/-!
Keep the actual launch, reaction plans and program-specific meaning
together. Both the generic promise client and the client's own reaction
rules receive the exact job sequence recorded by the VM.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEdgeComposition
open AsyncEdge (Driver Transition World)
open Flow.Linear (Code machine effect fetch)
open Flow (Runs)

variable {K D : Type}

variable {d : Driver K D} {s t : World K D} {jobs : List (Async.Job K)}

def Implementation.Passes (m : Implementation d) : Prop := ∃ s js t, m.Trace s js t

theorem Implementation.passes_iff (m : Implementation d) : m.Passes ↔ d.Passes := by
  constructor
  · rintro ⟨_,_,_,run⟩
    exact ⟨_,_,_,m.trace_iff.mp run⟩
  · rintro ⟨_,_,_,run⟩
    exact ⟨_,_,_,m.trace_iff.mpr run⟩

theorem Implementation.Trace.both {m : Implementation d} {c : PromiseSpec.Client K D}
    (run : m.Trace s jobs t) (law : PromiseSpec.Implements d c) :
    PromiseSpec.Conforms (PromiseSpec.callbacks d) jobs ∧ PromiseSpec.Conforms c jobs :=
  ⟨(m.conforms_iff (PromiseSpec.opaque_client d)).mp ⟨_,_,run⟩,
    (m.conforms_iff law).mp ⟨_,_,run⟩⟩

variable {T P : Type} {lex : String → Result T} {parse : T → Option P}
  {strict : Bool} {src : String} {drive : P → Driver K D}
  {build : ∀ p, Implementation (drive p)}

def File (lex : String → Result T) (parse : T → Option P)
    (drive : P → Driver K D) (build : ∀ p, Implementation (drive p))
    (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ (build p).Passes

theorem file_iff :
    File lex parse drive build strict src ↔
      ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ (drive p).Passes := by
  constructor
  · rintro ⟨ts,p,token,read,run⟩
    exact ⟨ts,p,token,read,(build p).passes_iff.mp run⟩
  · rintro ⟨ts,p,token,read,run⟩
    exact ⟨ts,p,token,read,(build p).passes_iff.mpr run⟩

theorem queue_iff :
    File lex parse drive build strict src ↔ PromiseSpec.Source lex parse drive strict src :=
  file_iff.trans PromiseSpec.source_iff.symm

theorem semantics_iff (c : P → PromiseSpec.Client K D)
    (law : ∀ p, PromiseSpec.Implements (drive p) (c p)) :
    File lex parse drive build strict src ↔
    ∃ ts p js, LexedWith lex strict src ts ∧ parse ts = some p ∧
      PromiseSpec.Conforms (c p) js := by
  constructor
  · rintro ⟨ts,p,token,read,s,js,t,run⟩
    exact ⟨ts,p,js,token,read,(run.both (law p)).2⟩
  · rintro ⟨ts,p,js,token,read,ev⟩
    obtain ⟨s,t,run⟩ := ((build p).conforms_iff (law p)).mpr ev
    exact ⟨ts,p,token,read,s,js,t,run⟩

end JsProof.Test262.AsyncEdgeComposition
