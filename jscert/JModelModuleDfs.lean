import JModelModuleTraversalTrace
import JModelModuleDelivery
import Test262ModuleDfs

/-!
The static DFS may register a dynamic request but never runs the
continuation on the same stack. Entry observes two synchronous log
entries. Both settlement orders deliver the namespace, and a later
request for the same component adds no new evaluation steps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TraversalDfs
open Test262 Test262.ModuleDfs
open ModuleImportReaction (Engine space)
open TraversalVisit (Sources Bodies)
open Flow (System)
open ModuleTraversal (World Trace)
variable {S W Q R : Type} {reader : System S Q R} {s : S}
  {p : ModuleDfs.Program} {files : List Modules.File}

theorem bodies_iff {fs bs} : Bodies reader s Read.child fs bs ↔ Read.Bodies fs bs := by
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
    Sources reader s Read.root Read.child ModuleDfs.Program.mk files p ↔
    Read.Reads files p := by
  constructor
  · rintro ⟨_,_,_,_,rfl,head,tail,rfl⟩
    exact .graph (ModuleRead.read_iff.mp head).1 (bodies_iff.mp tail)
  · intro h
    cases h with
    | graph head tail =>
      exact ⟨_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨head,rfl⟩,bodies_iff.mpr tail,rfl⟩

def invoke (p : ModuleDfs.Program) (h : ModuleDfs.Frame) (name : String) : Nat → Option ModuleDfs.Frame
  | 0 => ModuleDfs.action p h name
  | _ + 1 => none

abbrev Called (sys : System ModuleDfs.Frame Q R) (p : ModuleDfs.Program) :=
  TraversalTrace.Before sys (invoke p) p.name

theorem called_iff {sys : System ModuleDfs.Frame Q R} {h t tr} :
    Called sys p h tr t ↔ Calls p h tr t := by
  constructor
  · rintro ⟨before,rfl,run⟩
    induction before generalizing h with
    | nil =>
      cases TraversalTrace.empty.mp run
      exact .stop
    | cons pair tail ih =>
      obtain ⟨x,_|i⟩ := pair
      · obtain ⟨u,head,rest⟩ := TraversalTrace.cons.mp run
        have continued := ih rest
        cases tail <;> exact .next head continued
      · obtain ⟨u,head,_⟩ := TraversalTrace.cons.mp run
        cases head
  · intro h
    induction h with
    | stop => exact ⟨[],rfl,TraversalTrace.empty.mpr rfl⟩
    | next head _ ih => exact TraversalTrace.before_cons.mpr ⟨_,head,ih⟩

def Resumed (sys : System (World × W) Q R) (s : W) (log : System ModuleDfs.Frame Q R)
    (promise : System (Engine × W) Q R) (p : ModuleDfs.Program)
    (r : ModuleTraversal.Result) (h : ModuleDfs.Frame) (target : String) :=
  Modules.Links p.db p.name .ready ∧ Traversal.Static sys s p.code p.name r ∧
  Called log p {} r.last.trace h ∧ h.request = some target ∧
  r.plan.roots.lookup target = some p.name ∧ target ∈ r.last.finished ∧
  Modules.Resolves p.db (.query [] ⟨target,"then"⟩) .absent ∧
  (∀ late, ModuleDelivery.Delivered promise s space late true) ∧
  p.root.length = 2 ∧ h.log.entries = some [.text p.root.first,.text p.root.second]

theorem unchanged {sys : System (World × W) Q R} {s : W} {log : System ModuleDfs.Frame Q R}
    {promise : System (Engine × W) Q R} {r h target t}
    (done : Resumed sys s log promise p r h target)
    (again : Traversal.Next sys s p.code r target t) :
    t.last.trace = r.last.trace ∧ t.last.promises = r.last.promises ∧
    t.last.started = r.last.started ∧ t.last.finished = r.last.finished := by
  obtain ⟨_,walk,_,_,owner,_⟩ := done
  exact (Traversal.next_iff.mp again).unchanged (Traversal.static_iff.mp walk) owner

def GraphObservation (sys : System (World × W) Q R) (s : W) (log : System ModuleDfs.Frame Q R)
    (promise : System (Engine × W) Q R)
    (files : List Modules.File) : Prop :=
  ∃ p r h target, Sources sys (ModuleTraversal.first {},s) Read.root Read.child
    ModuleDfs.Program.mk files p ∧ ModuleSourceBinding.unique files = true ∧
    Resumed sys s log promise p r h target

theorem file (sys : System (World × W) Q R) (s : W) (log : System ModuleDfs.Frame Q R)
    (promise : System (Engine × W) Q R) :
    ModuleDfs.Pass files ↔ GraphObservation sys s log promise files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,r,h,target,v⟩
    exact ⟨p,r,h,target,sources_iff.mpr v.sources,v.names,v.linked,Traversal.static_iff.mpr v.staticRun,
      called_iff.mpr v.issued,v.request,v.owner,v.completed,v.ordinary,
      fun late => ModuleDelivery.delivered_iff.mpr (v.delivery late),v.length,v.order⟩
  · rintro ⟨p,r,h,target,parses,names,link,run,call,req,owner,done,ordinary,deliver,n,order⟩
    exact ⟨p,r,h,target,sources_iff.mp parses,names,link,Traversal.static_iff.mp run,called_iff.mp call,
      req,owner,done,ordinary,fun late => ModuleDelivery.delivered_iff.mp (deliver late),n,order⟩

end JsProof.JSCert.Registered.TraversalDfs
