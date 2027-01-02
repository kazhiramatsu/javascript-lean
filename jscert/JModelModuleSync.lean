import JModelModuleTraversalVisit
import JModelModuleSyncResume
import Test262ModuleSync

/-!
A genuine blocked readiness check at the original search budget
precludes all successful runs and prevents the deferred body from
writing. Conversely an untouched error for every possible body forces
a negative result from this same bounded check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SyncFile
open Test262 Test262.ModuleSync
open TraversalVisit (Sources Bodies)
open Flow (System)
variable {S W Q R : Type} {reader : System S Q R} {s : S}
  {p : ModuleSync.Program} {files : List Modules.File}

theorem bodies_iff {fs bs} : Bodies reader s Read.child fs bs ↔ Read.ReadsAll fs bs := by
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
    Sources reader s Read.root Read.child ModuleSync.Program.mk files p ↔
    Read.Reads files p := by
  constructor
  · rintro ⟨_,_,_,_,rfl,head,tail,rfl⟩
    exact .graph (ModuleRead.read_iff.mp head).1 (bodies_iff.mp tail)
  · intro h
    cases h with
    | graph head tail =>
      exact ⟨_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨head,rfl⟩,bodies_iff.mpr tail,rfl⟩

def Refusal (p : ModuleSync.Program) (e : ModuleSync.Event) :=
  (∃ q, SyncResume.Positioned p e q) ∧ SyncCheck.Available (outside p e) e.target false

theorem no_access {e} (h : Refusal p e) :
    ¬ SyncCheck.Answer (outside p e) [] [e.target] true := by
  intro run
  cases SyncCheck.unique ⟨_,h.2⟩ run

theorem blocked {e} {A : Type} (h : Refusal p e) (sys : System W Q R)
    (body : W → Except Runtime.Error A × W) (s : W) :
    Flow.Runs sys (SyncCheck.demand (outside p e) e.target body) s (.error .typeError) s :=
  SyncCheck.untouched h.2 body sys s

def GraphObservation (sys : System W Q R) (s : W)
    (async : Bool) (files : List Modules.File) : Prop :=
  ∃ p e, Sources sys s Read.root Read.child ModuleSync.Program.mk files p ∧
    ModuleSourceBinding.unique files = true ∧
    (∃ visited, Modules.Loads p.db [] [p.name] (.ready visited) ∧ visited.length = files.length) ∧
    Modules.Links p.db p.name .ready ∧ event p = some e ∧ e.async = async ∧ Refusal p e

theorem file (sys : System W Q R) (s : W) {async : Bool} :
    ModuleSync.Pass async files ↔ GraphObservation sys s async files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,e,h⟩
    obtain ⟨q,pos⟩ := h.position
    exact ⟨p,e,sources_iff.mpr h.parsed,h.distinct,h.loaded,h.linked,h.assertions,
      h.metadata,⟨q,SyncResume.between_iff.mpr pos⟩,SyncCheck.necessary h.fault⟩
  · rintro ⟨p,e,read,names,load,link,found,metadata,⟨q,pos⟩,refusal⟩
    have negative := SyncCheck.budget_iff.mp refusal
    obtain ⟨failed,impossible⟩ := refused negative
    exact ⟨p,e,sources_iff.mp read,names,load,link,found,metadata,
      ⟨q,SyncResume.between_iff.mp pos⟩,failed,impossible,
      fun body s => ModuleSync.untouched negative body s⟩

end JsProof.JSCert.Registered.SyncFile
