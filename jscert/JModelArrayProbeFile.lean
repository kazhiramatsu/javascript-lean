import JModelArrayProbeDispatch
import JModelPipeline

/-! The pre-action snapshot is returned as a witness. Equality of the
two heaps comes from the registration's actual end points. The program
performs no heap restoration to force that equality. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayProbeVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesProbes (Realm V Action Native Reference initial Invalid)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
variable {p : SpeciesProbes.Program} {h t u : Realm}

variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {src : String} {strict : Bool}

def main (p : SpeciesProbes.Program) : Code Realm :=
  (ask p).bind fun _ =>
  (install p).bind fun _ =>
  (traits p.queried.native).bind fun _ =>
  .read fun before =>
    (caught p.source p.fault p.action).bind fun _ => .done before

def Execution (p : SpeciesProbes.Program) (before after : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (main p) initial)
    (Flow.VM.start (.done before) after)

theorem execution_iff : Execution p h t ↔
    Question p ∧ SpeciesProbes.Assigned p h ∧
    SpeciesScripts.callable h (.object p.queried.native.id) = true ∧
    ¬ SpeciesEdits.HasConstruct h p.queried.native.id ∧
    SpeciesEdits.Sequence h (p.action.statements p.source p.fault) t := by
  rw [Execution,Flow.VM.execution_iff,main,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,query,more⟩
    obtain ⟨q,rfl⟩ := ask_iff.mp query
    obtain ⟨_,b,setup,after⟩ := Runs.bind_iff.mp more
    obtain ⟨_,c,kind,last⟩ := Runs.bind_iff.mp after
    obtain ⟨can,absent,rfl⟩ := traits_iff.mp kind
    obtain ⟨_,_,tr,done⟩ := Runs.bind_iff.mp (Runs.read_iff.mp last)
    cases done
    exact ⟨q,install_iff.mp setup,can,absent,sequence_iff.mp tr⟩
  · rintro ⟨q,setup,can,absent,tr⟩
    exact ⟨(),initial,ask_iff.mpr ⟨q,rfl⟩,Runs.bind_iff.mpr ⟨(),h,install_iff.mpr setup,
      Runs.bind_iff.mpr ⟨(),h,traits_iff.mpr ⟨can,absent,rfl⟩,Runs.read_iff.mpr
        (Runs.bind_iff.mpr ⟨(),t,sequence_iff.mpr tr,.done⟩)⟩⟩⟩

theorem incident (ran : Execution p h t) :
    ∃ out u, Runs machine (invoke p.source p.action) h out u ∧
      SpeciesScripts.matchesError u p.fault out = true ∧ Runs machine (series (later p.action)) u () t :=
  caught_iff.mp (sequence_iff.mpr (execution_iff.mp ran).2.2.2.2)

theorem deterministic (first : Execution p h t) {a b : Realm} (second : Execution p a b) :
    h = a ∧ t = b := by
  have eq := Option.some.inj ((Flow.Linear.trace_iff.mp first).symm.trans
    (Flow.Linear.trace_iff.mp second))
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

def Checked (p : SpeciesProbes.Program) := SpeciesProbes.valid p = true ∧ ∃ h, Execution p h h

theorem file : SpeciesProbes.Pass strict src ↔
    ∃ a b, Accepted sys s (AccessorScan.lexCut a b) SpeciesProbes.parse strict src Checked := by
  constructor
  · rintro ⟨a,b,ts,p,h,lex,parsed,valid,bound,read,probe,pre,can,absent,tr⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,p,lex,parsed,valid,h,
      execution_iff.mpr ⟨⟨bound,read,probe⟩,pre,can,absent,tr⟩⟩⟩
  · rintro ⟨a,b,ok⟩
    obtain ⟨ts,p,lex,parsed,valid,h,ran⟩ := accepted_iff.mp ok
    obtain ⟨⟨bound,read,probe⟩,pre,can,absent,tr⟩ := execution_iff.mp ran
    exact ⟨a,b,ts,p,h,lex,parsed,valid,bound,read,probe,pre,can,absent,tr⟩

end JsProof.JSCert.Registered.ArrayProbeVM
