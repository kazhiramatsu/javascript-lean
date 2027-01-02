import JModelModuleCacheBody

/-!
A static dependency and a later import share the module cache. The
target is requested only after the first dependencies have finished.
Follow the continuation from allocation through subscription, settlement
and its queued namespace observation, including the unhandled ledger.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TraversalCache
open Test262 Test262.ModuleCache
open ModuleLiveComposition (Created instantiate_iff)
open ModuleStep (changeState)
open TraversalVisit (Sources Bodies)
open Flow (System)
open ModuleTraversal (World Trace)
variable {S W Q R : Type} {reader : System S Q R} {s : S}
  {p : ModuleCache.Program} {files : List Modules.File}

theorem bodies_iff {fs bs} : Bodies reader s Read.body fs bs ↔ Read.Bodies fs bs := by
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
    Sources reader s Read.client Read.body ModuleCache.Program.mk files p ↔
    Read.Reads files p := by
  constructor
  · rintro ⟨_,_,_,_,rfl,head,tail,rfl⟩
    exact .graph (ModuleRead.read_iff.mp head).1 (bodies_iff.mp tail)
  · intro h
    cases h with
    | graph head tail =>
      exact ⟨_,_,_,_,rfl,ModuleRead.read_iff.mpr ⟨head,rfl⟩,bodies_iff.mpr tail,rfl⟩

def deliverImport (target : String) : Flow.Plan (ImportJobs × W) Q R Unit :=
  .read fun (q,s) =>
    .write (q.alloc,s) ((changeState fun v => v.subscribe q.fresh target).bind fun _ =>
      changeState fun v => v.settle q.fresh space)

theorem delivery_iff {m : System (ImportJobs × W) Q R} {target : String}
    {q t : ImportJobs} {w u : W} :
    Flow.Runs m (deliverImport target) (q,w) () (t,u) ↔ deliver q target = some t ∧ w = u := by
  rw [deliverImport,Flow.Runs.read_iff,Flow.Runs.write_iff]
  exact ModuleStep.Models.next
    (ModuleStep.step (f:=fun v : ImportJobs => v.subscribe q.fresh target))
    (ModuleStep.step (f:=fun v : ImportJobs => v.settle q.fresh space))

def ReadyGraph (sys : System (World × W) Q R) (w : W) (p : ModuleCache.Program)
    (r t : ModuleTraversal.Result) :=
  Modules.Links p.db p.name .ready ∧ Modules.Links p.db p.client.target .ready ∧
  Traversal.Static sys w p.before p.client.first r ∧
  Traversal.Next sys w p.code r p.client.target t ∧ p.client.first ∈ r.last.finished ∧
  p.client.target ∈ t.last.finished ∧ ModuleLive.lookup p.db p.client.target "then" = some .absent

theorem ready_iff {sys : System (World × W) Q R} {w : W} {r t} :
    ReadyGraph sys w p r t ↔ Ready p r t := by
  rw [ReadyGraph,Traversal.static_iff,Traversal.next_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩
  · intro h; exact ⟨h.entry,h.dynamic,h.dependencies,h.requested,h.first,h.target,h.ordinary⟩

theorem once {sys : System (World × W) Q R} {w : W} {r t}
    (ok : ReadyGraph sys w p r t) :
    t.last.started.Nodup ∧ t.last.finished.Nodup ∧ p.client.target ∈ t.last.started := by
  have h := ready_iff.mp ok
  have c := h.requested.terminal
  exact ⟨c.starts.once,c.ends.once,(c.starts.iff _).mp ((c.ends.iff _).mpr h.target)⟩

def GraphObservation (sys : System (World × W) Q R) (w : W)
    (promise : System (ImportJobs × W) Q R)
    (files : List Modules.File) : Prop :=
  ∃ p r t s u, Sources sys (ModuleTraversal.first {},w) Read.client Read.body
    ModuleCache.Program.mk files p ∧ ModuleSourceBinding.unique files = true ∧
    ReadyGraph sys w p r t ∧ Created p.db [] p.graph s ∧ CacheBody.Played p s t.last.trace u ∧
    (∃ q, Flow.Runs promise (deliverImport p.client.target) ({},w) () (q,w) ∧
      q.queue = [(p.client.target,space)] ∧ q.lookup 0 = some (.settled space) ∧ q.unhandled = []) ∧
    CacheBody.Expected p u

theorem file (sys : System (World × W) Q R) (w : W)
    (promise : System (ImportJobs × W) Q R) :
    ModuleCache.Pass files ↔ GraphObservation sys w promise files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,r,t,s,u,h⟩
    obtain ⟨q,reaction,obs⟩ := h.reaction
    exact ⟨p,r,t,s,u,sources_iff.mpr h.reads,h.names,ready_iff.mpr h.graph,
      instantiate_iff.mpr h.created,CacheBody.played_iff.mpr h.effects,
      ⟨q,delivery_iff.mpr ⟨reaction,rfl⟩,obs⟩,CacheBody.expected_iff.mpr h.done⟩
  · rintro ⟨p,r,t,s,u,read,names,ready,init,body,⟨q,delivered,obs⟩,result⟩
    exact ⟨p,r,t,s,u,sources_iff.mp read,names,ready_iff.mp ready,instantiate_iff.mp init,
      CacheBody.played_iff.mp body,⟨q,(delivery_iff.mp delivered).1,obs⟩,CacheBody.expected_iff.mp result⟩

end JsProof.JSCert.Registered.TraversalCache
