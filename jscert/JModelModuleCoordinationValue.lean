import JModelModuleLogic
import FlowModuleDeferredExports
import FlowModuleLiveFile
import JModelModuleFrontier

/-!
Instantiate the binding before a namespace read. A direct dependency
has already run. The bridge starts uncached. Both succeed only on a
positive phase check and end with the successful completion cached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CoordinationValue

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleCoordination
open ModuleLive (Env)
open ModuleLiveComposition (Created Trace instantiate_iff trace_iff)
open ModuleDeferredComposition (guarded guarded_handles get_iff)
variable {p : ModuleCoordination.Program} {v : Values.Datum} {b : ModuleCoordination.Binding}
  {s t : Env} {c : ModuleDeferred.Cell Env}

def Primed (p : ModuleCoordination.Program) (b : ModuleCoordination.Binding) (s : Env)
    (c : ModuleDeferred.Cell Env) :=
  if p.bridge.isSome then c = ⟨s,none⟩ else
    ∃ t, Trace p.db s [p.unitSource b] t ∧ c = ⟨t,some (.ok ())⟩

theorem primed_iff : Primed p b s c ↔ p.before b s = some c := by
  rw [Primed,Program.before]
  split
  · exact ⟨fun h => h ▸ rfl,fun h => (Option.some.inj h).symm⟩
  · constructor
    · rintro ⟨u,run,rfl⟩
      rw [(trace_iff.mp run).result]
      rfl
    · intro h
      obtain ⟨u,run,last⟩ := Objects.Assign.bind_some_iff.mp h
      exact ⟨u,trace_iff.mpr (ModuleLive.runs run),(Option.some.inj last).symm⟩

def Reads (p : ModuleCoordination.Program) (b : ModuleCoordination.Binding)
    (c : ModuleDeferred.Cell Env) (v : Values.Datum) (t : Env) :=
  SyncCheck.Available (p.atPhase (.evaluated true)) p.watches.target true ∧
    Flow.Runs (guarded (p.linked b).body)
      (ModuleDeferredComposition.get (p.linked b) (.name p.watches.key))
      c (.ok (.scalar v)) ⟨t,some (.ok ())⟩

theorem reads_iff : Reads p b c v t ↔
    ModuleSync.demand (p.atPhase (.evaluated true)) p.watches.target
      (ModuleDeferred.get (p.linked b) (.name p.watches.key)) c =
        some (.ok (.scalar v),⟨t,some (.ok ())⟩) := by
  rw [Reads,SyncCheck.budget_iff,get_iff (guarded_handles (p.linked b).body),ModuleSync.demand]
  cases ModuleSync.ready _ _ with
  | none => exact ⟨fun h => (nomatch h.1),fun h => nomatch h⟩
  | some y =>
    cases y with
    | false => exact ⟨fun h => (nomatch h.1),fun h => nomatch h⟩
    | true => exact ⟨fun h => congrArg some h.2,fun h => ⟨rfl,Option.some.inj h⟩⟩

def PublishedValue (p : ModuleCoordination.Program) (v : Values.Datum) :=
  ∃ b s c t, p.provided = some b ∧ Created p.db [] [p.unitSource b] s ∧
    Primed p b s c ∧ Reads p b c v t

theorem published_iff : PublishedValue p v ↔ Published p v := by
  simp only [PublishedValue,Published,instantiate_iff,primed_iff,reads_iff]

end JsProof.JSCert.Registered.CoordinationValue
