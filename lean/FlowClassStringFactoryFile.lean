import FlowClassFactoryObserve
import Test262StringFactory

/-! From the same parsed program and starting heap, the complete VM trace returns the actual conversion record and final frame. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine fetch insist expectTrue Confirms)
open StringScripts (World State codec)
open StringScripts.StringFlow (V OutcomeCode)
open StringCalls (lastMethod)
open StringAbrupt (site)

def program (p : Program) : Code (Strings.Trace State) :=
  (build p.build).bind fun _ =>
  .read fun f =>
    (heap.embed (call f p)).bind fun out =>
      (heap.embed (inspect p p.expected out)).bind fun _ => .done out

def Trace (p : Program) (out : Strings.Trace State) (u : Frame) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) (fresh p.initial))
    (Flow.VM.start (.done out) u)

theorem trace_iff {p out u} : Trace p out u ↔
    ∃ f i vs h, Prepared p.build p.initial f ∧
      f.scope.heap.extra.read p.build.instanceName = some (.object i) ∧
      StringCoercion.Ready (site p.method) f.scope.heap p.call (.object i) vs h ∧
      Strings.Executes f.ops h (p.method.plan (.object i) vs) out ∧
      Strings.Effects f.ops h out.events out.result out.heap ∧
      Observed p.method f h (p.method.plan (.object i) vs) p.expected out ∧ u = f.next out.heap := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨_,f,first,rest⟩
    have start := build_iff.mp first
    rw [Runs.read_iff,Runs.bind_iff] at rest
    obtain ⟨answer,_,hit,last⟩ := rest
    obtain ⟨t,run,rfl⟩ := heap.frame.mp hit
    obtain ⟨r,vs,h,ready,ran,eq⟩ := call_iff.mp run
    subst t
    obtain ⟨i,bound,rfl⟩ := receiver (p := p) start ready
    obtain ⟨_,_,obs,done⟩ := Runs.bind_iff.mp last
    obtain ⟨_,seen,rfl⟩ := heap.frame.mp obs
    obtain ⟨ok,rfl⟩ := (inspect_iff ran).mp seen
    cases done
    exact ⟨f,i,vs,h,start,bound,ready,ran,Strings.effects ran,ok,rfl⟩
  rintro ⟨f,i,vs,h,start,_,ready,ran,_,seen,rfl⟩
  exact ⟨(),f,build_iff.mpr start,.read (.bind
    (heap.frame.mpr ⟨out.heap,call_iff.mpr ⟨_,_,_,ready,ran,rfl⟩,rfl⟩)
    (.bind (heap.frame.mpr ⟨out.heap,(inspect_iff ran).mpr ⟨seen,rfl⟩,rfl⟩) .done))⟩

def Complete (p : Program) := ∃ out u, Trace p out u

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨out,u,trace⟩
    obtain ⟨f,i,vs,h,start,read,ready,ran,events,seen,_⟩ := trace_iff.mp trace
    exact ⟨StringCalls.specified _,f,i,vs,h,out,start,read,ready,ran,events,seen⟩
  rintro ⟨_,f,i,vs,h,out,start,read,ready,ran,events,seen⟩
  exact ⟨out,_,trace_iff.mpr ⟨f,i,vs,h,start,read,ready,ran,events,seen,rfl⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringFactory.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringFactory.FactoryFlow
