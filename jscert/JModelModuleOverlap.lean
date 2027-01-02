import JModelModuleOverlapQueue
import JModelModuleOverlapRelease
import Test262ModuleOverlap

/-!
The four DFS stages and the host's queue protocol use distinct stores.
The former fixes log order. The latter must finish, with all its report
obligations discharged, for every allowed early or late delivery choice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TraversalOverlap
open Test262 Test262.ModuleOverlap
open TraversalVisit (Sources Bodies)
open Flow (System)
variable {S W Q R : Type} {reader : System S Q R} {s : S}
  {p : ModuleOverlap.Program} {files : List Modules.File}

theorem bodies_iff {fs bs} : Bodies reader s Read.body fs bs ↔ Read.Bodies fs bs := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons head _ ih => exact .cons (ModuleRead.read_iff.mp head).1 ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons head _ ih => exact .cons (ModuleRead.read_iff.mpr ⟨head,rfl⟩) ih

theorem sources_iff :
    Sources reader s Read.root Read.body ModuleOverlap.Program.mk files p ↔
    Read.Reads files p := by
  constructor
  · rintro ⟨_,_,_,_,rfl,head,tail,rfl⟩
    exact .graph (ModuleRead.read_iff.mp head).1 (bodies_iff.mp tail)
  · intro h
    cases h with
    | graph head tail =>
      exact ⟨_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨head,rfl⟩,bodies_iff.mpr tail,rfl⟩

def Supplied (p : ModuleOverlap.Program) (l : Layout) :=
  (l.names p).Nodup ∧ ModuleTraversal.Covers (l.names p) (ModuleTraversal.Code.names p.code) ∧
  (∀ entry ∈ l.expected p, p.children.lookup entry.1 = some entry.2) ∧
  (∀ root ∈ p.requests, Modules.Links p.db root .ready) ∧
  ∀ k ∈ outputs, Modules.Resolves p.db (.query [] ⟨p.root.provider,k⟩) (.found ⟨p.root.provider,k⟩)

theorem supplied_iff {l} : Supplied p l ↔ Linked p l := by
  constructor
  · rintro ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,e⟩
  · intro h; exact ⟨h.unique,h.complete,h.reads,h.links,h.cells⟩

def GraphObservation (sys : System (Queue.Q × W) Q R) (w : W)
    (files : List Modules.File) : Prop :=
  ∃ p l stages t, Sources sys (Queue.engine,w) Read.root Read.body ModuleOverlap.Program.mk files p ∧
    ModuleSourceBinding.unique files = true ∧ Supplied p l ∧ OverlapRelease.Awakened p l stages t ∧
    p.root.expected = [.text l.first,.text l.second] ∧
    ∀ c, OverlapQueue.Completed sys w c

theorem file (sys : System (Queue.Q × W) Q R) (w : W) :
    ModuleOverlap.Pass files ↔ GraphObservation sys w files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,l,stages,t,h⟩
    exact ⟨p,l,stages,t,sources_iff.mpr h.parsed,h.names,supplied_iff.mpr h.bindings,
      OverlapRelease.awakened_iff.mpr h.scheduler,h.checked,fun c =>
        OverlapQueue.completed_iff.mpr (h.timing c)⟩
  · rintro ⟨p,l,stages,t,read,names,linked,awake,expected,receipts⟩
    exact ⟨p,l,stages,t,sources_iff.mp read,names,supplied_iff.mp linked,
      OverlapRelease.awakened_iff.mp awake,expected,fun c =>
        OverlapQueue.completed_iff.mp (receipts c)⟩

end JsProof.JSCert.Registered.TraversalOverlap
