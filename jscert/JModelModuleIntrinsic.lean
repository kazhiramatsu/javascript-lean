import JModelModuleIntrinsicChecks
import JModelModuleReuseRead
import FlowDynamicActiveDelivery

/-!
Use the exact parsed caller, its literal dependency and linked namespace.
The heap object created by Promise and the namespace in the settlement
model have independent identities. Schedule settlement only after the
synchronous script checks have completed on the pending promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IntrinsicFile
open Test262 Test262.DynamicIntrinsic
open DynamicActive (resolved settledOne)
open DynamicActiveComposition (Prepared Delivered prepared_iff delivered_iff)
open Flow (System Runs)
open Flow.Linear (machine)
open Modules (File)
variable {W Q R : Type} {sys : System W Q R} {s : W}
variable {root dep : File} {p : DynamicIntrinsic.Program} {m : DynamicReuse.Cache}
  {strict : Bool}

def Evidence (sys : System W Q R) (s : W) (strict : Bool) (root dep : File)
    (p : DynamicIntrinsic.Program) (m : DynamicReuse.Cache) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicIntrinsic.parse root.source) s p s ∧
    Runs machine (IntrinsicChecks.execute p) (DynamicIntrinsic.start,{}) [true,true,true,true,true,true,true,true]
      (issued,pending p) ∧
    Modules.Parse.ascii p.path = some dep.name ∧
    ReuseRead.Cached sys s .script root.name dep m ∧
    Prepared (.file dep.name) (pending p).requests [resolved] ∧
    Delivered (pending p).tasks [resolved] (settledOne resolved)

theorem evidence_iff : Evidence sys s strict root dep p m ↔ Completed strict root dep p m := by
  rw [Evidence,GoalRead.read_iff,and_iff_left rfl,IntrinsicChecks.script_iff,
    ReuseRead.cached_iff,prepared_iff,delivered_iff]
  constructor
  · rintro ⟨read,script,path,graph,prepared,settled⟩
    exact ⟨read,replaced,IntrinsicCreate.opened_iff.mp (IntrinsicCreate.opened p),
      (intrinsic p).2.1,rfl,observed,script,path,graph,prepared,settled,rfl,rfl,rfl⟩
  · intro h
    exact ⟨h.parsed,h.normal,h.path,h.graph,h.replies,h.settled⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (files : List File) : Prop :=
  ∃ root dep p m, files = [root,dep] ∧ Evidence sys s strict root dep p m

theorem file (sys : System W Q R) (s : W) (strict : Bool) (files : List File) :
    DynamicIntrinsic.Pass strict files ↔
    Observation sys s strict files := by
  unfold Observation
  constructor
  · rintro ⟨root,dep,p,m,eq,h⟩; exact ⟨_,_,_,_,eq,evidence_iff.mpr h⟩
  · rintro ⟨root,dep,p,m,eq,h⟩; exact ⟨_,_,_,_,eq,evidence_iff.mp h⟩

theorem separated (h : Evidence sys s strict root dep p m) :
    Runs machine (IntrinsicHeap.load 11 "Promise") (issued,pending p) 15 (issued,pending p) ∧
    Runs machine (IntrinsicHeap.load 16 "constructor") (issued,pending p) 4 (issued,pending p) ∧
    (∀ method, Inherited method) ∧
    (pending p).tasks.lookup 0 = some (.pending []) ∧
    (settledOne resolved).lookup 0 = some (.settled (.fulfilled (.object 0))) ∧
    (settledOne resolved).queue = [] ∧ (settledOne resolved).unhandled = [] ∧
    ModuleLive.get m.slots ⟨dep.name,ModuleLive.namespaceKey⟩ =
      some (.value (.space dep.name)) := by
  have run := evidence_iff.mp h
  exact ⟨IntrinsicHeap.load_iff.mpr ⟨(intrinsic p).2.2.2.2,rfl⟩,
    IntrinsicHeap.load_iff.mpr ⟨run.assertions.ctor,rfl⟩,run.assertions.methods,
    run.waiting,run.fulfilled,run.quiet.1,run.quiet.2,run.graph.dynamic⟩

end JsProof.JSCert.Registered.IntrinsicFile
