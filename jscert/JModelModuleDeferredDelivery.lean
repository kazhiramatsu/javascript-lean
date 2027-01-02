import JModelModuleLogic
import JModelModuleRead
import JModelModuleDeliveryWalk

/-!
Parse the setup and dependency list in order. The static setup and
dynamic target link separately in the same database. Run both paths
through the observed promise chain and inspect the log on each side
of the ordinary namespace read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DeferredDeliveryFile

attribute [local congr] ModuleLogic.witness
open Test262
open Flow (System)
open ModuleDeferredGraph (Dependency)
open ModuleDeferredGraph.Read (Dependencies dependency)
variable {W Q R : Type} {sys : System W Q R} {s : W}
  {files : List Modules.File} {p : ModuleDelivery.Program} {ds : List (String × Dependency)}

inductive Members (sys : System W Q R) (s : W) :
    List Modules.File → List (String × Dependency) → Prop where
  | nil : Members sys s [] []
  | cons : ModuleRead.Read sys dependency f s d s → Members sys s fs tail →
      Members sys s (f::fs) ((f.name,d)::tail)

theorem members_iff : Members sys s files ds ↔ Dependencies files ds := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons a _ ih => exact .cons (ModuleRead.read_iff.mp a).1 ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons a _ ih => exact .cons (ModuleRead.read_iff.mpr ⟨a,rfl⟩) ih

def Sources (sys : System W Q R) (s : W) (files : List Modules.File) (p : ModuleDelivery.Program) :=
  ∃ r fs e ds, files = r::fs ∧ ModuleRead.Read sys ModuleDelivery.Read.entry r s e s ∧
    Members sys s fs ds ∧ p = ⟨r.name,e,ds⟩

theorem sources_iff : Sources sys s files p ↔ ModuleDelivery.Read.Reads files p := by
  simp only [Sources,ModuleRead.read_iff,and_true,members_iff]
  constructor
  · rintro ⟨_,_,_,_,rfl,a,b,rfl⟩; exact .graph a b
  · intro h; cases h with
    | graph a b => exact ⟨_,_,_,_,rfl,a,b,rfl⟩

def GraphObservation (sys : System W Q R) (s : W)
    (files : List Modules.File) : Prop :=
  ∃ p v t, Sources sys s files p ∧ ModuleSourceBinding.unique files = true ∧
    p.closed = true ∧ Modules.Links p.graph.database p.name .ready ∧
    Modules.Links p.graph.database p.entry.target .ready ∧ DeliveryWalk.Prepared p v ∧
    DeliveryWalk.Access p v t ∧ DeliveryWalk.Results p v t

theorem file (sys : System W Q R) (s : W) :
    ModuleDelivery.Pass files ↔ GraphObservation sys s files := by
  unfold GraphObservation
  simp only [sources_iff,DeliveryWalk.prepared_iff,DeliveryWalk.access_iff,DeliveryWalk.results_iff]
  constructor
  · rintro ⟨p,v,t,h⟩
    exact ⟨p,v,t,h.parsed,h.unique,h.shape,h.entry,h.linked,h.started,h.reached,h.observation⟩
  · rintro ⟨p,v,t,a,b,c,d,e,f,g,h⟩; exact ⟨p,v,t,a,b,c,d,e,f,g,h⟩

end JsProof.JSCert.Registered.DeferredDeliveryFile
