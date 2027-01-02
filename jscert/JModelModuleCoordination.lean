import JModelModuleLogic
import JModelModuleRead
import JModelModuleCoordinationQueue
import JModelModuleCoordinationValue

/-!
Thread the scan of the four or five participating files through their
assigned grammar roles. Connect the observed phases to denial before
side effects and the final live namespace lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CoordinationFile

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleCoordination
open Flow (System)
variable {W Q R : Type} {sys : System W Q R} {s : W}
  {files : List Modules.File} {p : ModuleCoordination.Program}

inductive Sources (sys : System W Q R) (s : W) :
    List Modules.File → ModuleCoordination.Program → Prop where
  | direct : ModuleRead.Read sys Read.root r s e s → ModuleRead.Read sys Read.producer m s a s →
      ModuleRead.Read sys Read.watches w s b s → ModuleRead.Read sys Read.shared f s () s →
      Sources sys s [r,m,w,f] ⟨r.name,e,m.name,a,w.name,b,f.name,none⟩
  | via : ModuleRead.Read sys Read.root r s e s → ModuleRead.Read sys Read.producer m s a s →
      ModuleRead.Read sys Read.bridge d s v s → ModuleRead.Read sys Read.watches w s b s →
      ModuleRead.Read sys Read.shared f s () s →
      Sources sys s [r,m,d,w,f] ⟨r.name,e,m.name,a,w.name,b,f.name,some (d.name,v)⟩

theorem sources_iff : Sources sys s files p ↔ Read.Reads files p := by
  constructor
  · intro h
    cases h with
    | direct a b c d =>
      exact .direct (ModuleRead.read_iff.mp a).1 (ModuleRead.read_iff.mp b).1
        (ModuleRead.read_iff.mp c).1 (ModuleRead.read_iff.mp d).1
    | via a b c d e =>
      exact .via (ModuleRead.read_iff.mp a).1 (ModuleRead.read_iff.mp b).1
        (ModuleRead.read_iff.mp c).1 (ModuleRead.read_iff.mp d).1 (ModuleRead.read_iff.mp e).1
  · intro h
    cases h with
    | direct a b c d =>
      exact .direct (ModuleRead.read_iff.mpr ⟨a,rfl⟩) (ModuleRead.read_iff.mpr ⟨b,rfl⟩)
        (ModuleRead.read_iff.mpr ⟨c,rfl⟩) (ModuleRead.read_iff.mpr ⟨d,rfl⟩)
    | via a b c d e =>
      exact .via (ModuleRead.read_iff.mpr ⟨a,rfl⟩) (ModuleRead.read_iff.mpr ⟨b,rfl⟩)
        (ModuleRead.read_iff.mpr ⟨c,rfl⟩) (ModuleRead.read_iff.mpr ⟨d,rfl⟩)
        (ModuleRead.read_iff.mpr ⟨e,rfl⟩)

def GraphObservation (sys : System W Q R) (s : W)
    (files : List Modules.File) : Prop :=
  ∃ p, Sources sys s files p ∧ ModuleSourceBinding.unique files = true ∧ p.graph = true ∧
    Modules.Links p.db p.entry .ready ∧
    Modules.Resolves p.db (.query [] ⟨p.watches.target,p.watches.key⟩)
      (.found ⟨p.watches.target,p.watches.key⟩) ∧ p.probes = p.root.assertions ∧
    Frontier.Collected (p.atPhase .evaluating) [] [p.watches.target] [p.start] ∧
    (∃ a b, initial = some a ∧ CoordinationQueue.Schedule a path b ∧ report b = some points) ∧
    SyncCheck.Available (p.atPhase .evaluating) p.watches.target false ∧
    SyncCheck.Available (p.atPhase .asynchronous) p.watches.target false ∧
    SyncCheck.Answer (p.atPhase (.evaluated true)) [] [p.watches.target] true ∧
    CoordinationValue.PublishedValue p p.root.assertions.expected

theorem file (sys : System W Q R) (s : W) :
    ModuleCoordination.Pass files ↔ GraphObservation sys s files := by
  unfold GraphObservation
  simp only [sources_iff,Frontier.collected_iff,CoordinationQueue.schedule_iff,Frontier.blocked_iff,
    SyncCheck.answer_iff,CoordinationValue.published_iff]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,h.parsed,h.unique,h.graph,h.link,h.binding,h.slots,h.cycle,h.order,h.first,h.second,
      h.third,h.value⟩
  · rintro ⟨p,a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨p,a,b,c,d,e,f,g,h,i,j,k,l⟩

end JsProof.JSCert.Registered.CoordinationFile
