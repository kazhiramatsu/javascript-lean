import FlowClassStringOverrideAction

/-! A complete execution keeps the temporary closure table and the resulting heap together, projecting only the heap at script exit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride.OverrideFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap)
open StringFactory (keys)

def program (p : Program) : Flow.Linear.Code Frame Unit :=
  (install p.owner p.body).bind fun old =>
    .read fun f => heap.embed (inspectAfter p old f)

def Trace (p : Program) (w : World) :=
  ∃ ms, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) start)
    (Flow.VM.start (.done ()) ⟨w,ms⟩)

theorem trace_iff {p w} : Trace p w ↔ Runs p w := by
  constructor
  · rintro ⟨_,trace⟩
    obtain ⟨old,f,saved,rest⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    rw [Flow.Runs.read_iff,heap.frame] at rest
    obtain ⟨t,checked,eq⟩ := rest
    change StringCoercion.Frame.mk t f.methods = _ at eq
    cases eq
    obtain ⟨v,h,u,ran,recovered,seen⟩ := inspectAfter_iff.mp checked
    exact ⟨old,f,v,h,u,install_iff.mp saved,ran,recovered,read_back saved (recover_iff.mpr recovered),seen⟩
  rintro ⟨old,f,v,h,u,saved,ran,recovered,_,seen⟩
  exact ⟨f.methods,Flow.VM.execution_iff.mpr (.bind (install_iff.mpr saved)
    (.read (heap.frame.mpr ⟨w,inspectAfter_iff.mpr ⟨v,h,u,ran,recovered,seen⟩,rfl⟩)))⟩

def Complete (p : Program) := ∃ w, Trace p w

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨_,t⟩ => ⟨_,trace_iff.mp t⟩,fun ⟨_,r⟩ => ⟨_,trace_iff.mpr r⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringOverride.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringOverride.OverrideFlow
