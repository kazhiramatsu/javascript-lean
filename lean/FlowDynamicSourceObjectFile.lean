import FlowDynamicSourceObjectResponse
import Test262DynamicSourceObjectProof

/-!
Require actual ImportCall entry, a pending capability and a source
response trace with the given object identity for every host state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicSourceObjectComposition
open Modules (File)

open DynamicSourceObject (Reads resolved)
open DynamicActiveComposition (Trace literal literal_iff)

structure Obtained (strict : Bool) (source : String) (p : DynamicSourceObject.Program) : Prop where
  parsed : Reads strict source p
  reached : DynamicActive.Enters strict p.form
  ran : Trace strict (literal p strict) (p.snapshot strict)
  issued : (p.snapshot strict).declarations.entered = [.source p.specifier]
  name : Modules.Parse.ascii p.specifier = some "<module source>"
  request : (p.snapshot strict).batch.requests = [⟨0,.literal p.specifier,p.specifier,[]⟩]
  pending : (p.snapshot strict).batch.tasks.lookup 0 = some (.pending [])
  assertions : ∀ c ∈ (p.snapshot strict).comparisons, c.actual = c.expected
  completion : (p.snapshot strict).result = p.form.completion 0
  response : ∀ (σ : Type) (api : DynamicSource.Host σ) (s : σ) (id : Nat),
    Delivered api id (p.snapshot strict).batch s (resolved id) s
  fulfilled : ∀ id, (resolved id).fresh = 1 ∧
    (resolved id).lookup 0 = some (.settled (.fulfilled (.object id))) ∧
    (resolved id).queue = [] ∧ (resolved id).unhandled = []

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ root p, files = [root] ∧ Obtained strict root.source p

variable {strict : Bool} {files : List File}

theorem obtained_iff {source : String} {p : DynamicSourceObject.Program} :
    Obtained strict source p ↔ DynamicSourceObject.Obtained strict source p :=
  ⟨fun h => ⟨h.parsed,h.reached,literal_iff.mp h.ran,h.issued,h.name,h.request,h.pending,
    h.assertions,h.completion,fun σ api s id => delivered_iff.mp (h.response σ api s id),
    h.fulfilled⟩,
   fun h => ⟨h.parsed,h.reached,literal_iff.mpr h.ran,h.issued,h.name,h.request,h.pending,
    h.assertions,h.completion,fun σ api s id => delivered_iff.mpr (h.response σ api s id),
    h.fulfilled⟩⟩

theorem pass_iff : Pass strict files ↔ DynamicSourceObject.Pass strict files :=
  ⟨fun ⟨_,_,eq,h⟩ => ⟨_,_,eq,obtained_iff.mp h⟩,
   fun ⟨_,_,eq,h⟩ => ⟨_,_,eq,obtained_iff.mpr h⟩⟩

theorem sound (h : DynamicSourceObject.check strict files = true) : Pass strict files :=
  pass_iff.mpr (DynamicSourceObject.sound h)

theorem both (h : DynamicSourceObject.check true files = true) : ∀ strict, Pass strict files :=
  fun strict => pass_iff.mpr (DynamicSourceObject.both h strict)

end JsProof.Test262.DynamicSourceObjectComposition
