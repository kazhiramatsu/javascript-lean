import JModelModuleMirrorTag
import JModelModuleJSONLoad
import JModelModuleRead

/-!
A deferred JSON module has no value until its cell is first forced.
Retrieve the same object again from the warm cell. Field observations
are preserved for any call dispatcher in the original data heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.MirrorJSON
open Test262 Test262.ModuleMirror
open ModuleDeferred (Cell Linked)
open ModuleDeferredComposition (guarded guarded_handles force force_iff)
open Flow (System Runs)
open Objects (ObjectId Object)

variable {Q R : Type} {loader : System ModuleJSON.Loaded Q R}
  {heap : System GeneratorMeta.Store Q R} {files : List Modules.File} {j : ModuleMirror.JSON}
  {id : ObjectId} {obj : Object}

def Decoded (loader : System ModuleJSON.Loaded Q R) (files : List Modules.File)
    (j : ModuleMirror.JSON) :=
  ∃ f dep request d checks data, files = [f,dep] ∧
    ModuleRead.Read loader (Read.entry .json) f {} ⟨request,.json d checks⟩ {} ∧
    Runs loader (ModuleJSONLoad.accept dep) {} () data ∧ j = ⟨f.name,request,d,checks,dep,data⟩

theorem decoded_iff : Decoded loader files j ↔ JSON.Reads files j := by
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,read,load,rfl⟩
    exact .pair (ModuleRead.read_iff.mp read).1 (ModuleJSONLoad.accept_iff.mp load)
  · intro h
    cases h with
    | pair read load =>
      exact ⟨_,_,_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨read,rfl⟩,
        ModuleJSONLoad.accept_iff.mpr load,rfl⟩

def dereference : ModuleDeferred.Result Unit →
    ModuleDeferredComposition.Code ModuleMirror.Slot Objects.Value
  | .error e => .done (.error e)
  | .ok () => .read fun c =>
    match c.state with
    | some v => .done (.ok v)
    | none => .done (.error .reference)

def readOnce : ModuleDeferredComposition.Code ModuleMirror.Slot Objects.Value :=
  force.bind dereference

theorem read_iff {s t v} :
    Runs (guarded j.body) readOnce s v t ↔ j.get s = (v,t) := by
  rw [readOnce,Runs.bind_iff,JSON.get]
  constructor
  · rintro ⟨reply,u,forced,read⟩
    rw [(force_iff (guarded_handles j.body)).mp forced]
    cases reply with
    | error => cases read; rfl
    | ok nothing =>
      cases nothing
      rw [dereference,Runs.read_iff] at read
      cases h : u.state with
      | none => rw [h] at read; cases read; simp [h]
      | some => rw [h] at read; cases read; simp [h]
  · intro result
    cases h : ModuleDeferred.evaluate j.body s with
    | mk reply u =>
      refine ⟨reply,u,(force_iff (guarded_handles j.body)).mpr h,?_⟩
      rw [h] at result
      cases reply with
      | error => cases result; exact .done
      | ok nothing =>
        cases nothing
        rw [dereference,Runs.read_iff]
        cases field : u.state <;> simp only [field] at result <;> cases result <;> exact .done

def field (calls : Objects.Calls Unit) (id : ObjectId) (e : Expectation) :
    Flow.Plan GeneratorMeta.Store Q R (Objects.Completion GeneratorMeta.V) :=
  .action (fun h => Objects.get calls h id e.key (.object id) 1) "failed JSON field lookup"

def Inspected (heap : System GeneratorMeta.Store Q R) (j : ModuleMirror.JSON)
    (id : ObjectId) (e : Expectation) :=
  ∀ calls, Runs heap (field calls id e) j.loaded.heap (.normal (.primitive e.value)) j.loaded.heap

theorem inspected_iff {e} : Inspected heap j id e ↔ e.Reads j id := by
  constructor
  · intro h calls; exact Objects.get_iff.mpr (Runs.action_iff.mp (h calls))
  · intro h calls; exact Runs.action_iff.mpr (Objects.get_iff.mp (h calls))

def Ready (loader : System ModuleJSON.Loaded Q R) (heap : System GeneratorMeta.Store Q R)
    (files : List Modules.File) (j : ModuleMirror.JSON) (id : ObjectId) (o : Object) :=
  Decoded loader files j ∧ j.format ∧
  Runs heap (ModuleJSONRead.data j.file.source) ModuleJSON.Data.initial (.object id) j.loaded.heap ∧
  ModuleLive.lookup j.graph.db j.file.name "default" = some (.found ⟨j.file.name,"*default*"⟩) ∧
  Modules.Links j.graph.db j.name .ready ∧ ModuleSync.Checks j.phase [] [j.file.name] true ∧
  (∀ m : Linked ModuleMirror.Slot, MirrorTag.Unforced m ⟨none,none⟩ j.tag) ∧
  Runs (guarded j.body) readOnce ⟨none,none⟩ (.ok (.object id)) (installed id) ∧
  Runs (guarded j.body) readOnce (installed id) (.ok (.object id)) (installed id) ∧
  j.loaded.heap.node id = some o ∧ ModuleLive.string "object" = .scalar j.expected.typeName ∧
  o.prototype = some 0 ∧ Inspected heap j id j.expected.first ∧ Inspected heap j id j.expected.second

theorem ready_iff : Ready loader heap files j id obj ↔ JSONPass files j id obj := by
  constructor
  · rintro ⟨dec,fmt,data,bound,link,check,tag,first,again,node,ty,proto,x,y⟩
    exact ⟨decoded_iff.mp dec,fmt,Runs.action_iff.mp data,bound,link,check,
      fun m => MirrorTag.unforced_iff.mp (tag m),read_iff.mp first,read_iff.mp again,
      node,ty,proto,inspected_iff.mp x,inspected_iff.mp y⟩
  · intro h
    exact ⟨decoded_iff.mpr h.read,h.format,Runs.action_iff.mpr h.parsed,h.resolved,h.linked,h.ready,
      fun m => MirrorTag.unforced_iff.mpr (h.tag m),read_iff.mpr h.firstRead,read_iff.mpr h.repeated,
      h.object,h.typeName,h.prototype,inspected_iff.mpr h.first,inspected_iff.mpr h.second⟩

end JsProof.JSCert.Registered.MirrorJSON
