import Test262ModuleResourceExit
import Test262ModuleTreeWorld

/-!
The importer resolves both exports through the module linker. Installing
a resource and then updating the flag changes only the exporter's flag
cell. The proof quantifies over the incoming world so the live read also
holds in the presence of unrelated initialized cells.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleResource
open Objects Objects.Resources

open ModuleTree (World put read fetch live put_here put_other)

structure Source where
  root : String
  owner : String
  hook : Hook
  deriving Repr

def client (s : Source) : ModuleTree.Source :=
  ⟨s.root,[.request {name := s.owner} (.named "disposed" "disposed"),
    .request {name := s.owner} (.named "resource" "resource")],[]⟩

def exported : Modules.Record :=
  {locals := ["disposed","resource"],
   exports := [⟨"disposed",.own "disposed"⟩,⟨"resource",.own "resource"⟩]}

def db (s : Source) : Modules.Table :=
  match s.hook.site with
  | .self => [(s.root,.valid {locals := ["disposed","resource","_"]})]
  | .provider => [(s.root,.valid (client s).info),(s.owner,.valid exported)]

def disposed (s : Source) : ModuleTree.Cell := ⟨s.owner,"disposed"⟩
def resource (s : Source) : ModuleTree.Cell := ⟨s.owner,"resource"⟩
def flag (b : Bool) := Async.Value.scalar (.flag b)

def links (s : Source) :=
  decide (Modules.link (db s) s.root = some .ready) &&
    match s.hook.site with
    | .self => decide (s.root = s.owner)
    | .provider =>
      decide (s.root ≠ s.owner) &&
      decide ((client s).locate (db s) "disposed" = some (disposed s)) &&
      decide ((client s).locate (db s) "resource" = some (resource s))

structure Linked (s : Source) : Prop where
  linked : Modules.Links (db s) s.root .ready
  own : s.hook.site = .self → s.root = s.owner
  imports : s.hook.site = .provider →
    s.root ≠ s.owner ∧
    (client s).locate (db s) "disposed" = some (disposed s) ∧
    (client s).locate (db s) "resource" = some (resource s)

theorem linked {s} (h : links s = true) : Linked s := by
  unfold links at h
  obtain ⟨graph,rest⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Modules.link_sound (of_decide_eq_true graph),?_,?_⟩
  · intro own
    rw [own] at rest
    exact of_decide_eq_true rest
  · intro pair
    rw [pair] at rest
    simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
    exact ⟨rest.1.1,rest.1.2,rest.2⟩

theorem separate (s : Source) : resource s ≠ disposed s := by
  intro h
  exact (by decide : "resource" ≠ "disposed") (congrArg Modules.Binding.localName h)

def install (s : Source) (w : World) :=
  put (put w (disposed s) (flag s.hook.initial)) (resource s) (.object 0)

def mark (s : Source) (w : World) :=
  put (install s w) (disposed s) (flag s.hook.assignment)

theorem installed (s : Source) (w : World) :
    read (install s w) (disposed s) = some (flag s.hook.initial) ∧
    read (install s w) (resource s) = some (.object 0) := by
  unfold ModuleTree.read install
  rw [put_other _ _ _ _ (separate s),put_here,put_here]
  exact ⟨rfl,rfl⟩

theorem marked (s : Source) (w : World) :
    read (mark s w) (disposed s) = some (flag s.hook.assignment) ∧
    read (mark s w) (resource s) = some (.object 0) := by
  unfold ModuleTree.read mark
  rw [put_here,put_other _ _ _ _ (Ne.symm (separate s))]
  exact ⟨rfl,(installed s w).2⟩

theorem Linked.visible {s} (h : Linked s) (site : s.hook.site = .provider) (w : World) :
    fetch (db s) (client s) (mark s w) "disposed" = some (flag s.hook.assignment) ∧
    fetch (db s) (client s) (mark s w) "resource" = some (.object 0) := by
  obtain ⟨_,a,b⟩ := h.imports site
  refine ⟨live (install s w) a,?_⟩
  unfold ModuleTree.fetch
  rw [b]
  exact (marked s w).2

end JsProof.Test262.ModuleResource
