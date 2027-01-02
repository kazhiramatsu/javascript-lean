import JModelModuleUnit
import JModelModuleMirrorJSON

/-!
A cold tag check uses no module evaluation. Enumerating namespace keys
triggers the live declaration body. Both subsequent descriptor reads
must use the activated environment, including the lookup that misses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.MirrorFile
open Test262 Test262.ModuleMirror
open ModuleDeferredComposition (guarded guarded_handles keys_iff own_iff)
open ModuleLiveComposition (Trace Created trace_iff instantiate_iff)
open Flow (System Runs)

variable {Q R : Type} {loader : System ModuleJSON.Loaded Q R} {files : List Modules.File}
  {p : ModuleMirror.Script} {s after : ModuleLive.Env} {xs : List String} {mode : ModuleMirror.Mode}

def Decoded (loader : System ModuleJSON.Loaded Q R) (mode : ModuleMirror.Mode)
    (files : List Modules.File) (p : ModuleMirror.Script) :=
  ∃ root dep e u, files = [root,dep] ∧ ModuleRead.Read loader (Read.entry mode) root {} e {} ∧
    Runs loader (ModuleUnit.source dep) {} u {} ∧ p = ⟨root.name,e,u⟩

theorem decoded_iff : Decoded loader mode files p ↔ Script.Reads mode files p := by
  constructor
  · rintro ⟨_,_,_,_,rfl,root,dep,rfl⟩
    exact .pair (ModuleRead.read_iff.mp root).1 (ModuleUnit.source_iff.mp dep).1
  · intro h
    cases h with
    | pair root dep =>
      exact ⟨_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨root,rfl⟩,ModuleUnit.source_iff.mpr ⟨dep,rfl⟩,rfl⟩

def Enumerated (q : ModuleMirror.Shape) (p : ModuleMirror.Script) (s : ModuleLive.Env)
    (xs : List String) (after : ModuleLive.Env) :=
  let m := p.namespaceObject xs
  let sys := guarded m.body
  q.reflects p.dependency.name ∧ ModuleSync.Checks p.phase [] [p.dependency.name] true ∧
  Trace p.db s [p.dependency] after ∧
  Runs sys (ModuleDeferredComposition.keys m) ⟨s,none⟩ (.ok q.keys) (activated after) ∧
  Runs sys (ModuleDeferredComposition.own m (.name q.name)) (activated after)
    (.ok (some q.expected)) (activated after) ∧
  Runs sys (ModuleDeferredComposition.own m (.name q.absent)) (activated after)
    (.ok none) (activated after)

theorem enumerated_iff {q} : Enumerated q p s xs after ↔ Inspected q p s xs after := by
  have impl := guarded_handles (p.namespaceObject xs).body
  simp only [Enumerated,trace_iff,keys_iff impl,own_iff impl _]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩; exact ⟨a,b,c,d,e,f⟩
  · intro h; exact ⟨h.reflection,h.ready,h.body,h.first,h.descriptor,h.absent⟩

def Checked (p : ModuleMirror.Script) (s : ModuleLive.Env) (xs : List String) :
    ModuleMirror.Probe → Prop
  | .tag d => MirrorTag.Unforced (p.namespaceObject xs) ⟨s,none⟩ d
  | .exotic q => ∃ t, Enumerated q p s xs t
  | .json .. => False

theorem checked_iff {q} : Checked p s xs q ↔ Observed p s xs q := by
  constructor
  · intro h
    cases q with
    | tag =>
      obtain ⟨a,b⟩ := MirrorTag.unforced_iff.mp h
      exact .tag a b
    | exotic => obtain ⟨_,run⟩ := h; exact .surface (enumerated_iff.mp run)
    | json => exact False.elim h
  · intro h
    cases h with
    | tag a b => exact MirrorTag.unforced_iff.mpr ⟨a,b⟩
    | surface done => exact ⟨_,enumerated_iff.mpr done⟩

def Live (loader : System ModuleJSON.Loaded Q R) (mode : ModuleMirror.Mode)
    (files : List Modules.File) (p : ModuleMirror.Script) (s : ModuleLive.Env) (xs : List String) :=
  Decoded loader mode files p ∧ p.shape ∧ p.dependency.code.all ModuleMirror.closed = true ∧
  Modules.Links p.db p.name .ready ∧ Created p.db [] [p.dependency] s ∧
  ModuleNamespace.names p.db p.dependency.name = some xs ∧ Checked p s xs p.entry.probe

theorem live_iff : Live loader mode files p s xs ↔ ScriptPass mode files p s xs := by
  rw [Live,decoded_iff,instantiate_iff,checked_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩
  · intro h; exact ⟨h.read,h.target,h.consts,h.linked,h.instantiated,h.exports,h.observations⟩

def GraphObservation (loader : System ModuleJSON.Loaded Q R) (heap : System GeneratorMeta.Store Q R)
    (mode : ModuleMirror.Mode) (files : List Modules.File) : Prop :=
  if mode == .json then ∃ j id o, MirrorJSON.Ready loader heap files j id o
    else ∃ p s xs, Live loader mode files p s xs

theorem file (loader : System ModuleJSON.Loaded Q R) (heap : System GeneratorMeta.Store Q R) :
    ModuleMirror.Pass mode files ↔ GraphObservation loader heap mode files := by
  unfold GraphObservation
  rw [ModuleMirror.Pass]
  split
  · constructor
    · rintro ⟨j,id,o,h⟩; exact ⟨j,id,o,MirrorJSON.ready_iff.mpr h⟩
    · rintro ⟨j,id,o,h⟩; exact ⟨j,id,o,MirrorJSON.ready_iff.mp h⟩
  · constructor
    · rintro ⟨p,s,xs,h⟩; exact ⟨p,s,xs,live_iff.mpr h⟩
    · rintro ⟨p,s,xs,h⟩; exact ⟨p,s,xs,live_iff.mp h⟩

end JsProof.JSCert.Registered.MirrorFile
