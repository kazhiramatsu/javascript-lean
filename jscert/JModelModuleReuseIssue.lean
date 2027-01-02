import FlowDynamicActiveRequest
import FlowDynamicActiveDelivery
import Test262DynamicReuse

/-!
Every import site allocates its own promise. Both requests are submitted
even for identical names. The two entries may resolve to one namespace
without identifying the promises. All orders with no handlers are kept.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ReuseIssue
open Test262 Test262.DynamicReuse
open Flow (Runs)
open Flow.Linear (machine)
open DynamicActive (Batch Tasks)
open DynamicActiveComposition (Code capability capability_eq Prepared Delivered)

variable {W : Type} {x y : W} {s t : Batch} {i j : Nat} {path : String} {p : Paths}

def pair (p : Paths) : Code W (Nat × Nat) :=
  (capability (.literal p.left) false).bind fun i =>
    (capability (.literal p.right) false).bind fun j => .done (i,j)

theorem pair_iff : Runs machine (pair p) (x,s) (i,j) (y,t) ↔
    x = y ∧ issue p s = some (i,j,t) := by
  rw [Flow.Linear.runs_iff,pair,Flow.Linear.sequence,capability_eq,issue,DynamicActive.dispatched]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,capability_eq,DynamicActive.dispatched]
  dsimp only [Option.bind_eq_bind,Option.bind,Option.pure_def]
  rw [Flow.Linear.effect]
  simp only [Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨c,a,b,d⟩
  · rintro ⟨c,a,b,d⟩; exact ⟨⟨a,b⟩,c,d⟩

theorem fresh_pair (p : Paths) (s : Batch) (x : W) :
    Runs machine (pair p) (x,s) (s.tasks.fresh,s.tasks.fresh+1) (x,last p s) ∧
    Async.Value.same (.promise s.tasks.fresh) (.promise (s.tasks.fresh+1)) = false ∧
    (last p s).tasks.lookup s.tasks.fresh = some (.pending []) ∧
    (last p s).tasks.lookup (s.tasks.fresh+1) = some (.pending []) :=
  ⟨pair_iff.mpr ⟨rfl,(fresh p s).1⟩,(fresh p s).2⟩

def Sent (path : String) (p : Paths) :=
  Modules.Parse.ascii p.left = some path ∧ Modules.Parse.ascii p.right = some path ∧
    Runs machine (pair p) ((),{}) (0,1) ((),last p {}) ∧ (last p {}).tasks = blank Unit ∧
    Prepared (.file path) (last p {}).requests [DynamicInvoke.reply 0,DynamicInvoke.reply 1]

theorem sent_iff : Sent path p ↔ Issued path p := by
  rw [Sent,pair_iff,DynamicActiveComposition.prepared_iff]
  constructor
  · rintro ⟨a,b,⟨_,c⟩,d,e⟩; exact ⟨a,b,c,(fresh_pair p {} ()).2.1,d,e⟩
  · intro h; exact ⟨h.first,h.next,⟨rfl,h.calls⟩,h.pending,h.replies⟩

def Quiet (s : Tasks) :=
  ∀ ids, DynamicInvoke.Covers s ids →
    ∃ t, Delivered s (ids.map DynamicInvoke.reply) t ∧ t.queue = [] ∧ t.unhandled = [] ∧
      t.lookup 0 = some (.settled DynamicInvoke.answer) ∧
      t.lookup 1 = some (.settled DynamicInvoke.answer)

def Distinct (path : String) (p : Paths) :=
  Sent path p ∧ objectId 0 ≠ objectId 1 ∧ PromiseView 0 ∧ PromiseView 1 ∧ Quiet (last p {}).tasks

theorem distinct_iff : Distinct path p ↔ Distinguished path p := by
  rw [Distinct,sent_iff]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨a,a.distinct,b,c,d,?_⟩
    intro ids covers
    obtain ⟨t,ran,h⟩ := e ids covers
    exact ⟨t,DynamicActiveComposition.delivered_iff.mp ran,h⟩
  · intro h
    refine ⟨h.imports,h.differentObjects,h.first,h.second,?_⟩
    intro ids covers
    obtain ⟨t,ran,quiet⟩ := h.quiet ids covers
    exact ⟨t,DynamicActiveComposition.delivered_iff.mpr ran,quiet⟩

end JsProof.JSCert.Registered.ReuseIssue
