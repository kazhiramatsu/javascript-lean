import Test262ModuleCoordinationGraph

/-!
The first two reads throw before executing any part of the module.
Once the async component has settled, read the exported binding through
the linked namespace. The protocol allows the binding to be local to
the async producer or in a separate synchronous dependent module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleCoordination
open Modules (File)
open ModuleSync (ready Checks demand Inputs)
open ModuleFrontier (gather Gathers)
open Values (Datum)

def check (files : List File) : Bool :=
  match Read.decode files with
  | none => false
  | some p =>
    let target := p.watches.target
    ModuleSourceBinding.unique files && p.graph &&
    decide (Modules.link p.db p.entry = some .ready) &&
    decide (ModuleLive.resolve p.db target p.watches.key =
      some (.found ⟨target,p.watches.key⟩)) &&
    decide (p.probes = p.root.assertions) &&
    decide (gather (p.atPhase .evaluating) target = some [p.start]) &&
    decide (ready (p.atPhase .evaluating) target = some false) &&
    decide (ready (p.atPhase .asynchronous) target = some false) &&
    decide (ready (p.atPhase (.evaluated true)) target = some true) &&
    decide (result p = some p.root.assertions.expected)

structure Blocked (g : Inputs) (name : String) : Prop where
  denied : Checks g [] [name] false
  impossible : ¬ Checks g [] [name] true
  noWrite : ∀ {σ α : Type} (f : σ → Except Runtime.Error α × σ) (s : σ),
    demand g name f s = some (.error .typeError,s)

theorem blocked {g name} (h : ready g name = some false) : Blocked g name :=
  ⟨(ModuleSync.refused h).1,(ModuleSync.refused h).2,ModuleSync.untouched h⟩

def Published (p : Program) (v : Datum) : Prop :=
  ∃ b s c t, p.provided = some b ∧
    ModuleLive.instantiate p.db [p.unitSource b] = some s ∧ p.before b s = some c ∧
    demand (p.atPhase (.evaluated true)) p.watches.target
      (ModuleDeferred.get (p.linked b) (.name p.watches.key)) c =
        some (.ok (.scalar v),⟨t,some (.ok ())⟩)

theorem published {p v} (h : result p = some v) : Published p v := by
  unfold result at h
  obtain ⟨b,hb,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨s,hs,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨pair,ht,h⟩ := Objects.Assign.bind_some_iff.mp h
  rcases pair with ⟨_ | (_ | _ | _ | _),t,cached⟩ <;> try contradiction
  rcases cached with _ | (_ | ⟨⟩) <;> try contradiction
  cases h
  exact ⟨b,s,c,t,hb,hs,hc,ht⟩

structure Verified (files : List File) (p : Program) : Prop where
  parsed : Read.Reads files p
  unique : ModuleSourceBinding.unique files = true
  graph : p.graph = true
  link : Modules.Links p.db p.entry .ready
  binding : Modules.Resolves p.db (.query [] ⟨p.watches.target,p.watches.key⟩)
    (.found ⟨p.watches.target,p.watches.key⟩)
  slots : p.probes = p.root.assertions
  cycle : Gathers (p.atPhase .evaluating) [] [p.watches.target] [p.start]
  order : ∃ s t, initial = some s ∧ Runs s path t ∧
    report t = some [.evaluating,.asynchronous,.evaluated true]
  first : Blocked (p.atPhase .evaluating) p.watches.target
  second : Blocked (p.atPhase .asynchronous) p.watches.target
  third : Checks (p.atPhase (.evaluated true)) [] [p.watches.target] true
  value : Published p p.root.assertions.expected

def Pass (files : List File) : Prop := ∃ p, Verified files p

theorem sound {files} (h : check files = true) : Pass files := by
  unfold check at h
  split at h
  · contradiction
  next p parsed =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩ := h
    exact ⟨p,Read.decoded parsed,a,b,Modules.link_sound c,Modules.resolve_sound d,e,
      ModuleFrontier.walked f,execution,blocked g,blocked i,ModuleSync.searched j,published k⟩

end JsProof.Test262.ModuleCoordination
