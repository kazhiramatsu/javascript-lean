import JModelModuleIdentityPool
import JModelModuleUnit

/-!
A root, a bridge and a leaf source are parsed in distinct roles.
Instantiate and run the eager leaf before comparing the namespaces
obtained by ordinary, deferred, forwarded and dynamic requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IdentityFile
open Test262 Test262.ModuleIdentity
open ModuleLiveComposition (Created Trace instantiate_iff trace_iff)
open Flow (System Runs)

variable {W Q R : Type} {sys : System W Q R} {s : W}
  {p : ModuleIdentity.Program} {files : List Modules.File}

def Decoded (sys : System W Q R) (s : W) (files : List Modules.File) (p : ModuleIdentity.Program) :=
  ∃ r f d e b u, files = [r,f,d] ∧
    ModuleRead.Read sys Read.entry r s e s ∧ ModuleRead.Read sys Read.forward f s b s ∧
    Runs sys (ModuleUnit.source d) s u s ∧ p = ⟨r.name,e,f.name,b,u⟩

theorem decoded_iff : Decoded sys s files p ↔ Read.Reads files p := by
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,root,via,leaf,rfl⟩
    exact .graph (ModuleRead.read_iff.mp root).1 (ModuleRead.read_iff.mp via).1
      (ModuleUnit.source_iff.mp leaf).1
  · intro h
    cases h with
    | graph a b c =>
      exact ⟨_,_,_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨a,rfl⟩,
        ModuleRead.read_iff.mpr ⟨b,rfl⟩,ModuleUnit.source_iff.mpr ⟨c,rfl⟩,rfl⟩

def GraphObservation (sys : System W Q R) (s : W)
    (files : List Modules.File) : Prop :=
  ∃ p, Decoded sys s files p ∧ ModuleSourceBinding.unique files = true ∧ shape p ∧
    Modules.admissible p.entry.record = true ∧ Modules.admissible p.bridge.record = true ∧
    p.leaf.code.all ModuleMirror.closed = true ∧ Modules.Links p.db p.name .ready ∧
    Modules.Links p.db p.entry.dynamic.request.name .ready ∧
    Modules.Resolves p.db (.query [] ⟨p.entry.via.request.name,p.entry.external⟩)
      (.found ⟨p.middle,p.bridge.binding⟩) ∧
    (∃ keys, ModuleNamespace.names p.db p.leaf.name = some keys) ∧
    (∃ a b, Created p.db [] [p.leaf] a ∧ Trace p.db a [p.leaf] b) ∧ NamespacePool.Correct p

theorem file (sys : System W Q R) (s : W) :
    ModuleIdentity.Pass files ↔ GraphObservation sys s files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨a,b,created,run⟩ := h.eager
    exact ⟨p,decoded_iff.mpr h.parsed,h.unique,h.linked,h.valid.1,h.valid.2,h.closed,h.root,
      h.later,h.exportBinding,h.exported,⟨a,b,instantiate_iff.mpr created,trace_iff.mpr run⟩,
      (NamespacePool.agreement_iff h.linked).mpr h.comparisons⟩
  · rintro ⟨p,read,names,linked,root,via,closed,a,b,binding,keys,⟨s,t,init,run⟩,compared⟩
    exact ⟨p,decoded_iff.mp read,names,linked,⟨root,via⟩,closed,a,b,binding,keys,
      ⟨s,t,instantiate_iff.mp init,trace_iff.mp run⟩,(NamespacePool.agreement_iff linked).mp compared⟩

end JsProof.JSCert.Registered.IdentityFile
