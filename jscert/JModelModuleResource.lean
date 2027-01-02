import JModelModuleResourceHooks
import JModelModuleRead
import Test262ModuleResource

/-!
A module scope without the helper has a different grammar. In a pair the
client must request the supplied provider. No other file can be ignored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ResourceFiles
open Test262 Test262.ModuleResource
open Flow (System)
open ModuleRead (Single Pair single_iff pair_iff)

variable {W Q R : Type}

def Observed (sys : System W Q R) (w : W) (hook : Bool) (files : List Modules.File) : Prop :=
  if hook then
    Single sys w Read.own files (fun f h =>
      ModuleSourceBinding.unique [f] = true ∧ h.site = .self ∧
      ResourceHooks.Checked ⟨f.name,f.name,h⟩) ∨
    Pair sys w Read.importer Read.supplier files (fun f d target h =>
      ModuleSourceBinding.unique [f,d] = true ∧ target = d.name ∧ h.site = .provider ∧
      ResourceHooks.Checked ⟨f.name,d.name,h⟩)
  else
    Single sys w Read.scope files (fun f s =>
      ModuleSourceBinding.unique [f] = true ∧ ResourceScopes.Evaluated s)

theorem file (sys : System W Q R) (w : W) {hook : Bool} {files : List Modules.File} :
    ModuleResource.Pass hook files ↔ Observed sys w hook files := by
  constructor
  · intro passed
    cases passed with
    | scope unique parsed run =>
      exact single_iff.mpr ⟨_,_,rfl,parsed,unique,ResourceScopes.evaluated_iff.mpr run⟩
    | own unique parsed site h =>
      exact Or.inl (single_iff.mpr ⟨_,_,rfl,parsed,unique,site,ResourceHooks.checked_iff.mpr h⟩)
    | imported unique parse child site h =>
      exact Or.inr (pair_iff.mpr ⟨_,_,_,_,rfl,parse,child,unique,rfl,site,ResourceHooks.checked_iff.mpr h⟩)
  · cases hook with
    | false =>
      intro h
      obtain ⟨f,s,rfl,ast,unique,done⟩ := single_iff.mp h
      exact .scope unique ast (ResourceScopes.evaluated_iff.mp done)
    | true =>
      rintro (one|two)
      · obtain ⟨f,h,rfl,ast,unique,site,done⟩ := single_iff.mp one
        exact .own unique ast site (ResourceHooks.checked_iff.mp done)
      · obtain ⟨f,g,target,h,rfl,p,q,unique,eq,site,done⟩ := pair_iff.mp two
        subst target
        exact .imported unique p q site (ResourceHooks.checked_iff.mp done)

end JsProof.JSCert.Registered.ResourceFiles
