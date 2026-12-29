import Test262ModuleIdentityRun
import Test262ModuleMirrorSurface
import Test262ModuleSourceExport

/-!
This fragment has a closed producer, a bridge with one deferred
namespace export, and a root using all four paths. Both links must
succeed. The eager evaluation runs once before the dynamic import.
The namespace table is parametric in every prior valid allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleIdentity
open Modules (File)

def Entry.record (e : Entry) : Modules.Record :=
  Modules.record [.request e.eager.request (.namespaceObject e.eager.name),
    .request e.first.request (.namespaceObject e.first.name),
    .request e.second.request (.namespaceObject e.second.name),
    .request e.via.request (.named e.external e.via.name),
    .declaration e.dynamic.name .pure]

def Bridge.record (b : Bridge) : Modules.Record :=
  Modules.record ((ModuleDeferredGraph.Edge.deferred b.owner b.binding).items ++
    [.publish b.binding b.binding])

def Program.db (p : Program) : Modules.Table :=
  (p.name,.valid p.entry.record) :: (p.middle,.valid p.bridge.record) ::
    ModuleLive.database [p.leaf]

def shape (p : Program) : Prop :=
  p.entry.via.request = {name := p.middle} ∧ p.bridge.owner = p.leaf.name ∧
  p.entry.eager.request = {name := p.leaf.name} ∧
  p.entry.first.request = {name := p.leaf.name,deferred := true} ∧
  p.entry.second.request = {name := p.leaf.name,deferred := true} ∧
  p.entry.dynamic.request = {name := p.leaf.name,deferred := true}

instance (p : Program) : Decidable (shape p) := by unfold shape; infer_instance

def Program.evaluated (p : Program) : Option ModuleLive.Env := do
  let s ← ModuleLive.instantiate p.db [p.leaf]
  ModuleLive.run p.db s [p.leaf]

def check (files : List File) : Bool :=
  match Read.decode files with
  | none => false
  | some p => ModuleSourceBinding.unique files && decide (shape p) &&
    Modules.admissible p.entry.record && Modules.admissible p.bridge.record &&
    p.leaf.code.all ModuleMirror.closed &&
    decide (Modules.link p.db p.name = some .ready) &&
    decide (Modules.link p.db p.entry.dynamic.request.name = some .ready) &&
    decide (ModuleLive.resolve p.db p.entry.via.request.name p.entry.external =
      some (.found ⟨p.middle,p.bridge.binding⟩)) &&
    (ModuleNamespace.names p.db p.leaf.name).isSome && p.evaluated.isSome &&
    decide (p.entry.comparisons = [true,true,true,false])

def Agreement (p : Program) := ∀ s, Valid s →
  ∃ obs last, p.exec s = some (obs,last) ∧ Valid last ∧ Extends s last ∧
    last.lookup ⟨p.leaf.name,true⟩ = some obs.first ∧
    last.lookup ⟨p.leaf.name,false⟩ = some obs.eager ∧
    obs.assertions = p.entry.comparisons

theorem identity {p} (h : shape p)
    (expected : p.entry.comparisons = [true,true,true,false]) : Agreement p := by
  obtain ⟨_,b,e,f,g,d⟩ := h
  intro s ok
  unfold Program.exec
  rw [b,e,f,g,d,expected]
  exact reuse ok p.leaf.name

structure Verified (files : List File) (p : Program) : Prop where
  parsed : Read.Reads files p
  unique : ModuleSourceBinding.unique files = true
  linked : shape p
  valid : Modules.admissible p.entry.record = true ∧ Modules.admissible p.bridge.record = true
  closed : p.leaf.code.all ModuleMirror.closed = true
  root : Modules.Links p.db p.name .ready
  later : Modules.Links p.db p.entry.dynamic.request.name .ready
  exportBinding : Modules.Resolves p.db
    (.query [] ⟨p.entry.via.request.name,p.entry.external⟩) (.found ⟨p.middle,p.bridge.binding⟩)
  exported : ∃ keys, ModuleNamespace.names p.db p.leaf.name = some keys
  eager : ∃ s t, ModuleLive.instantiate p.db [p.leaf] = some s ∧
    ModuleLive.Runs p.db s [p.leaf] t
  comparisons : Agreement p

def Pass (files : List File) : Prop := ∃ p, Verified files p

private theorem present {α : Type} (value : Option α) :
    value.isSome = true ↔ ∃ x, value = some x := by
  cases value with
  | none => exact ⟨fun h => by contradiction,fun ⟨_,h⟩ => by contradiction⟩
  | some x => exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩

theorem sound {files} (h : check files = true) : Pass files := by
  unfold check at h
  split at h
  · contradiction
  next p decoded =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,present] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨u,m⟩,a⟩,b⟩,c⟩,r⟩,d⟩,v⟩,k⟩,t,run⟩,ex⟩ := h
    obtain ⟨s,first,last⟩ := Objects.Assign.bind_some_iff.mp run
    exact ⟨p,Read.decoded decoded,u,m,⟨a,b⟩,c,Modules.link_sound r,Modules.link_sound d,
      Modules.resolve_sound v,k,⟨s,t,first,ModuleLive.runs last⟩,identity m ex⟩

end JsProof.Test262.ModuleIdentity
