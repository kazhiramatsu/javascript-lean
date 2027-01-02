import JModelModuleTraversalQueue
import Test262ModuleCacheContinue

/-!
Static evaluation and a later cached request use the same launch and
drain transitions. A cached request inherits the prior DFS roots and
the environment of completed modules. Only its pending graph is reset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Traversal
open Test262 Test262.ModuleTraversal
open TraversalQueue (beginOne drainQueue)
open TraversalVisit (Walk walk_iff)

variable {W Q R : Type} {sys : Flow.System (World × W) Q R}
  {db : Code} {p : Plan} {w t : World} {s u : W} {name : String}
  {r a b : ModuleTraversal.Result}

def jobs (db : Code) (p : Plan) (n : Nat) : Flow.Plan (World × W) Q R Unit :=
  (ModuleStep.walk (beginOne db) p.initial).bind fun _ => drainQueue db (p.graph db) n

theorem jobs_iff :
    (∃ n, Flow.Runs sys (jobs db p n) (w,s) () (t,u)) ↔
    (∃ v, Launches db w p.initial v ∧ Drains db (p.graph db) v t) ∧ s = u := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨_,⟨v,a⟩,begun,rest⟩ := Flow.Runs.bind_iff.mp h
    obtain ⟨starts,rfl⟩ := TraversalQueue.launches_iff.mp begun
    obtain ⟨drain,rfl⟩ := TraversalQueue.drained_iff.mp ⟨n,rest⟩
    exact ⟨⟨v,starts,drain⟩,rfl⟩
  · rintro ⟨⟨v,starts,drain⟩,rfl⟩
    obtain ⟨n,rest⟩ := (TraversalQueue.drained_iff (sys:=sys) (s:=s)).mpr ⟨drain,rfl⟩
    exact ⟨n,Flow.Runs.bind_iff.mpr ⟨(),(v,s),TraversalQueue.launches_iff.mpr ⟨starts,rfl⟩,rest⟩⟩

def Evaluation (sys : Flow.System (World × W) Q R) (s : W) (db : Code)
    (base : Plan) (init : Plan → World) (name : String) (r : ModuleTraversal.Result) :=
  Walk db base [.visit name] r.plan ∧
  (∃ n, Flow.Runs sys (jobs db r.plan n) (init r.plan,s) () (r.last,s)) ∧
  Closed db r.plan r.last

abbrev Static (sys : Flow.System (World × W) Q R) (s : W) (db : Code) :=
  Evaluation sys s db {} first

abbrev Next (sys : Flow.System (World × W) Q R) (s : W) (db : Code) (r : ModuleTraversal.Result) :=
  Evaluation sys s db (ModuleCache.saved r.plan) (ModuleCache.beginNext r)

theorem static_iff : Static sys s db name r ↔ Runs db name r := by
  rw [Static,Evaluation,walk_iff,jobs_iff]
  constructor
  · rintro ⟨walk,⟨turn,_⟩,closed⟩; exact ⟨walk,turn,closed⟩
  · intro h; exact ⟨h.walk,⟨h.turn,rfl⟩,h.terminal⟩

theorem next_iff : Next sys s db r name a ↔ ModuleCache.Extends db r name a := by
  rw [Next,Evaluation,walk_iff,jobs_iff]
  constructor
  · rintro ⟨walk,⟨turn,_⟩,closed⟩; exact ⟨walk,turn,closed⟩
  · intro h; exact ⟨h.walk,⟨h.turn,rfl⟩,h.terminal⟩

theorem all_modules {x : String} (h : Static sys s db name r) (member : x ∈ Code.names db) :
    x ∈ r.last.started ∧ x ∈ r.last.finished ∧ r.last.active.pending x = 0 :=
  (static_iff.mp h).executed member

theorem unique {W' Q' R' : Type} {sys' : Flow.System (World × W') Q' R'} {s' : W'}
    (h : Static sys s db name a) (k : Static sys' s' db name b) : a = b :=
  (static_iff.mp h).unique (static_iff.mp k)

theorem next_unique {W' Q' R' : Type} {sys' : Flow.System (World × W') Q' R'} {s' : W'}
    (h : Next sys s db r name a) (k : Next sys' s' db r name b) : a = b :=
  (next_iff.mp h).unique (next_iff.mp k)

end JsProof.JSCert.Registered.Traversal
