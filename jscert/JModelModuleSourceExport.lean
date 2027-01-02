import JModelModuleLogic
import JModelModuleSourceRealm
import Test262ModuleSourceExport
import FlowLinear

/-!
A single forwarder and two star paths use different ordered file lists.
Store the imported binding before observing it. Namespace access reads
through its recorded owner, whereas the named cell already holds a value.
The identity supplied by the host ranges over all successful loads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceExport

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleSourceBinding
open ModuleSourceRealm (realm moduleObject abstractCtor abstractProto className callable wasmProto)
open SourceSlots (Machine)
open Flow (Runs)
open GeneratorMeta (key ascii)
variable {sys : Machine} {files : List Modules.File} {p : ModuleSourceBinding.Program}

def Decoded (sys : Machine) (files : List Modules.File) (p : ModuleSourceBinding.Program) :=
  (∃ root dep i f, files = [root,dep] ∧
    ModuleRead.Read sys Read.importer root realm i realm ∧
    ModuleRead.Read sys Read.forwarder dep realm f realm ∧ p = ⟨i,.single dep.name f⟩) ∨
  (∃ root first second hub i a b g, files = [root,first,second,hub] ∧
    ModuleRead.Read sys Read.importer root realm i realm ∧
    ModuleRead.Read sys Read.forwarder first realm a realm ∧
    ModuleRead.Read sys Read.forwarder second realm b realm ∧
    ModuleRead.Read sys Read.bridge hub realm g realm ∧
    p = ⟨i,.double hub.name g first.name a second.name b⟩)

theorem decoded_iff : Decoded sys files p ↔ Read.Reads files p := by
  simp only [Decoded,ModuleRead.read_iff,and_true]
  constructor
  · rintro (⟨_,_,_,_,rfl,h,f,rfl⟩|⟨_,_,_,_,_,_,_,_,rfl,h,a,b,g,rfl⟩)
    · exact .single h f
    · exact .double h a b g
  · intro h
    cases h with
    | single x y => exact .inl ⟨_,_,_,_,rfl,x,y,rfl⟩
    | double x y z w => exact .inr ⟨_,_,_,_,_,_,_,_,rfl,x,y,z,w,rfl⟩

def bindAndRead (load : Loader) (owner : String) (b : Modules.Binding) (access : Access) :
    Flow.Linear.Code (Option Cell) Cell :=
  Flow.Linear.fetch (bindImport load owner b access) fun c =>
    .write (some c) (.read fun now =>
      Flow.Linear.fetch (now.bind (ModuleSourceBinding.read load owner b)) .done)

theorem received_iff {load : Loader} {owner : String} {b : Modules.Binding} {access : Access} {v : Cell} :
    (∃ c, Runs Flow.Linear.machine (bindAndRead load owner b access) none v (some c)) ↔
      observe load owner b access = some v := by
  rw [observe]
  constructor
  · rintro ⟨i,h⟩
    rw [Flow.Linear.runs_iff,bindAndRead,Flow.Linear.lookup] at h
    obtain ⟨c,found,h⟩ := Objects.Assign.bind_some_iff.mp h
    simp only [Flow.Linear.effect,Option.bind_some,Flow.Linear.lookup] at h
    obtain ⟨val,got,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    rw [found,Option.bind_some,got]
  · intro h
    obtain ⟨c,found,got⟩ := Objects.Assign.bind_some_iff.mp h
    refine ⟨c,?_⟩
    rw [Flow.Linear.runs_iff,bindAndRead,Flow.Linear.lookup,found,Option.bind_eq_bind,Option.bind_some]
    simp only [Flow.Linear.effect,Option.bind_some,Flow.Linear.lookup,got]
    rfl

def Observed (sys : Machine) (p : ModuleSourceBinding.Program) :=
  Modules.Resolves p.graph.database p.goal (.found (location reserved)) ∧
  p.importer.expected = ascii "object" ∧
  (∀ (load : Loader) id, load reserved = some id →
    ∃ c, Runs Flow.Linear.machine (bindAndRead load p.importer.owner (location reserved) p.importer.access)
      none (.immutable (.object id)) (some c)) ∧
  className (.object moduleObject) = GeneratorMeta.str "WebAssembly.Module" ∧
  callable moduleObject = false ∧ callable abstractCtor = true ∧
  Runs sys (SourceSlots.read abstractCtor (key "prototype")) realm (.normal (.object abstractProto)) realm ∧
  Objects.Reach realm moduleObject abstractProto ∧
  ModuleSourceRealm.Parent moduleObject wasmProto ∧ ModuleSourceRealm.Parent wasmProto abstractProto

def GraphObservation (sys : Machine)
    (stars : Bool) (files : List Modules.File) : Prop :=
  ∃ p, Decoded sys files p ∧ unique files = true ∧ p.graph.isDouble = stars ∧
    Graph.Closed p.importer p.graph ∧ Observed sys p

theorem file (sys : Machine) {stars : Bool} {files : List Modules.File} :
    ModuleSourceBinding.Pass stars files ↔ GraphObservation sys stars files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,h⟩
    have brand := h.instanceCheck
    exact ⟨p,decoded_iff.mpr h.parsed,h.names,h.shape,h.linked,h.resolved,h.expected,
      fun l i got => received_iff.mpr (h.received l i got),brand.tag,brand.ordinary,
      brand.constructor,SourceSlots.read_iff.mpr brand.prototype,brand.chain,brand.concrete⟩
  · rintro ⟨p,parsed,names,shape,closed,res,kind,found,tag,ordinary,ctor,probe,path,edges⟩
    exact ⟨p,decoded_iff.mp parsed,names,shape,closed,res,fun _ other => other.unique res,
      kind,fun l i got => received_iff.mp (found l i got),rfl,tag,ordinary,ctor,
      SourceSlots.read_iff.mp probe,path,edges⟩

end JsProof.JSCert.Registered.SourceExport
