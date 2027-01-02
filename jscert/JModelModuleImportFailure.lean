import JModelModuleImportAbort
import JModelModuleRead

/-!
Import failure connects the two files to the linked dependency's
instantiated environment, the exact first rejected initializer and the
report callback. Neither a rejected parse nor a link error counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImportAbort
open Test262 Test262.ModuleImportFailure
open Test262.ModuleImportReaction (Engine)
open Flow (Plan System Runs)
open ModuleDelivery

variable {W Q R : Type} {sys : System (ModuleLive.Env × W) Q R}
  {jobs : System (Engine × W) Q R} {w : W}

def instantiate (owner : String) (items : List Item) : Plan (ModuleLive.Env × W) Q R Unit :=
  ModuleStep.changeState fun _ => initial owner items

theorem instantiate_iff {owner : String} {items : List Item} {s : ModuleLive.Env} :
    Runs sys (instantiate owner items) ([],w) () (s,w) ↔ initial owner items = some s := by
  rw [instantiate,ModuleStep.step]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

def Result (sys : System (ModuleLive.Env × W) Q R) (jobs : System (Engine × W) Q R)
    (w : W) (f g : Modules.File) (c : Client) (items : List Item) : Prop :=
  ModuleSourceBinding.unique [f,g] = true ∧ c.request = g.name ∧
  Modules.admissible (ModuleLive.record (moduleSource g.name items).code) = true ∧
  Modules.Links (db g.name items) g.name .ready ∧
  ∃ s t, Runs sys (instantiate g.name items) ([],w) () (s,w) ∧
    Walk sys jobs w g.name c.message items s t ∧ Inspected c.message ∧
    ∀ late, Delivered jobs w failed late true

def GraphObservation (sys : System (ModuleLive.Env × W) Q R) (jobs : System (Engine × W) Q R)
    (w : W)
    (files : List Modules.File) : Prop :=
  ModuleRead.Pair sys ([],w) Read.client Read.body files (Result sys jobs w)

theorem file (sys : System (ModuleLive.Env × W) Q R) (jobs : System (Engine × W) Q R)
    (w : W) {files : List Modules.File} :
    ModuleImportFailure.Pass files ↔ GraphObservation sys jobs w files := by
  unfold GraphObservation
  rw [ModuleRead.pair_iff]
  constructor
  · rintro ⟨f,g,c,items,s,t,order,h⟩
    exact ⟨f,g,c,items,order,h.entry,h.child,h.unique,h.requested,h.valid,h.linked,
      s,t,instantiate_iff.mpr h.allocated,walk_iff.mpr h.cause,inspected_iff.mpr h.observed,
      fun late => delivered_iff.mpr (h.done late)⟩
  · rintro ⟨f,g,c,items,order,p,q,names,target,ok,link,s,t,init,run,error,done⟩
    exact ⟨f,g,c,items,s,t,order,p,q,names,target,ok,link,instantiate_iff.mp init,
      walk_iff.mp run,inspected_iff.mp error,fun late => delivered_iff.mp (done late)⟩

end JsProof.JSCert.Registered.ImportAbort
