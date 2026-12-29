import Test262ModuleMirrorReflect
import Test262ModuleSyncReady

/-!
Read the default binding of a deferred JSON import. Parsing allocates
the data before linking. Evaluation publishes this cached value once.
All later member references reach the same object. The field checks
produce ordinary [[Get]] derivations, not just comparisons of JSON text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleMirror
open ModuleDeferred (Cell Body Linked evaluate)
open Modules (File)
open ModuleJSON (Graph Loaded)
open Objects (Object ObjectId)

structure JSON where
  name : String
  request : Modules.Request
  tag : ModuleNamespace.Descriptor
  expected : DataChecks
  file : File
  loaded : Loaded

def JSON.graph (j : JSON) : Graph :=
  ⟨⟨j.name,[⟨j.request,.namespaceObject "ns"⟩],[],none⟩,j.loaded⟩

def JSON.phase (j : JSON) : ModuleSync.Inputs :=
  ⟨j.graph.db,fun n => if n == j.name then .evaluating else .linked false⟩

def JSON.format (j : JSON) : Prop :=
  j.request = ⟨j.file.name,.json,true⟩ ∧ Modules.fileFormat j.name = some .javascript ∧
  Modules.fileFormat j.file.name = some .json

instance (j : JSON) : Decidable j.format := by unfold JSON.format; infer_instance

open ModuleSourceBinding.Read (parse Parsed parsed)

def json : List File → Option JSON
  | [r,d] => do
    let ⟨req,.json desc expected⟩ ← parse (Read.entry .json) r | none
    return ⟨r.name,req,desc,expected,d,← ({} : Loaded).add d⟩
  | _ => none

inductive JSON.Reads : List File → JSON → Prop where
  | pair : Parsed (Read.entry .json) r ⟨req,.json desc exp⟩ →
    ({} : Loaded).add d = some out →
    Reads [r,d] ⟨r.name,req,desc,exp,d,out⟩

theorem jsonRead {files j} (ok : json files = some j) : JSON.Reads files j := by
  unfold json at ok
  split at ok
  · obtain ⟨e,read,h⟩ := Objects.Assign.bind_some_iff.mp ok
    split at h
    · obtain ⟨_,load,h⟩ := Objects.Assign.bind_some_iff.mp h
      cases h
      exact .pair (parsed read) load
    · contradiction
  · contradiction

theorem JSON.Reads.source {files j} (read : JSON.Reads files j) :
    ({} : Loaded).add j.file = some j.loaded := by cases read; assumption

abbrev Slot := Option Objects.Value

def JSON.body (j : JSON) : Body Slot := fun s =>
  match j.graph.value j.file.name with
  | some v => (.ok (),some v)
  | none => (.error .reference,s)

def JSON.get (j : JSON) (c : Cell Slot) : ModuleDeferred.Result Objects.Value × Cell Slot :=
  match evaluate j.body c with
  | (.ok (),t) =>
    match t.state with
    | some v => (.ok v,t)
    | none => (.error .reference,t)
  | (.error e,t) => (.error e,t)

def installed (id : ObjectId) : Cell Slot := ⟨some (.object id),some (.ok ())⟩

theorem installed_once {j : JSON} {id} (ok : j.graph.value j.file.name = some (.object id)) :
    j.get ⟨none,none⟩ = (.ok (.object id),installed id) ∧
    j.get (installed id) = (.ok (.object id),installed id) := by
  constructor
  · have step : j.body none = (.ok (),some (.object id)) := by rw [JSON.body,ok]
    rw [JSON.get,ModuleDeferred.first step]
    rfl
  · rfl

def Expectation.key (e : Expectation) := Objects.Key.string (ModuleNamespace.units e.field)

def Expectation.holds (e : Expectation) (o : Object) :=
  ModuleJSON.dataField o e.key = some (.primitive e.value)

instance (e o) : Decidable (Expectation.holds e o) := by unfold Expectation.holds; infer_instance

def Expectation.Reads (e : Expectation) (j : JSON) (id : ObjectId) :=
  ∀ call, Objects.Get call j.loaded.heap id e.key (.object id) 1 (.normal (.primitive e.value),j.loaded.heap)

def JSON.correct (j : JSON) (o : Object) : Prop :=
  j.format ∧ Modules.link j.graph.db j.name = some .ready ∧
  ModuleSync.ready j.phase j.file.name = some true ∧
  deferredTag = j.tag ∧ ModuleLive.string "object" = .scalar j.expected.typeName ∧
  o.prototype = some 0 ∧ j.expected.first.holds o ∧ j.expected.second.holds o

instance (j o) : Decidable (JSON.correct j o) := by unfold JSON.correct; infer_instance

def validateJSON (files : List File) : Bool := Id.run do
  let some j := json files | return false
  let some (.object id) := j.graph.value j.file.name | return false
  let some o := j.loaded.heap.node id | return false
  return decide (j.correct o)

structure JSONPass (files : List File) (j : JSON) (id : ObjectId) (o : Object) : Prop where
  read : JSON.Reads files j
  format : j.format
  parsed : ModuleJSON.Data.parse ModuleJSON.Data.initial j.file.source = some (.object id,j.loaded.heap)
  resolved : ModuleLive.lookup j.graph.db j.file.name "default" = some (.found ⟨j.file.name,"*default*"⟩)
  linked : Modules.Links j.graph.db j.name .ready
  ready : ModuleSync.Checks j.phase [] [j.file.name] true
  tag : ∀ (m : Linked Slot), tagTests m ⟨none,none⟩ = (.ok (expectedTag j.tag),⟨none,none⟩) ∧
    j.tag.enumerable = false
  firstRead : j.get ⟨none,none⟩ = (.ok (.object id),installed id)
  repeated : j.get (installed id) = (.ok (.object id),installed id)
  object : j.loaded.heap.node id = some o
  typeName : ModuleLive.string "object" = .scalar j.expected.typeName
  prototype : o.prototype = some 0
  first : j.expected.first.Reads j id
  second : j.expected.second.Reads j id

theorem validatedJSON {files} (ok : validateJSON files = true) :
    ∃ j id o, JSONPass files j id o := by
  unfold validateJSON at ok
  simp only [Id.run,pure] at ok
  split at ok
  next j source =>
    split at ok
    next id cached =>
      split at ok
      next o node =>
        obtain ⟨fmt,link,ready,tag,ty,proto,a,b⟩ := of_decide_eq_true ok
        have read := jsonRead source
        have hit := ModuleJSON.cache_hit cached
        obtain ⟨v,p,_,lookup⟩ := ModuleJSON.parsed_json fmt.2.2 read.source
        have eq := Option.some.inj (lookup.symm.trans hit.2)
        rw [eq] at p
        have reads := installed_once cached
        exact ⟨j,id,o,read,fmt,p,hit.1,Modules.link_sound link,ModuleSync.searched ready,
          fun m => stable tag m _,reads.1,reads.2,node,ty,proto,
          ModuleJSON.field_get a node,ModuleJSON.field_get b node⟩
      · contradiction
    · contradiction
  · contradiction

end JsProof.Test262.ModuleMirror
