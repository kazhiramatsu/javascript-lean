import FlowModuleDeferredGraphWalk

/-!
The entry module cannot start before every task in the initial
dependency graph and every job of the induced FIFO has completed.
The compiler depth is existential for the unbounded Initial relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open ModuleDeferredGraph (visits)

def prepare (p : Graph) (n : Nat) : Code World Unit :=
  (collect p p.root.edges []).bind fun names => walk p n (visits names [])

def Scheduled (p : Graph) (jobs : List Job) (w : World) : Prop :=
  ∃ n first, LinearJobs.Trace processor (prepare p n) quiet {} first jobs w

def Initial (p : Graph) (w : World) : Prop := ∃ jobs, Scheduled p jobs w

variable {p : Graph} {s t : World}

theorem prepared : (∃ n, effect (prepare p n) {} = some ((),s)) ↔
    ∃ names, ModuleDeferredGraph.collect p {} p.root.edges [] = some names ∧
      Walks p {} (visits names []) s := by
  constructor
  · rintro ⟨n,run⟩
    rw [prepare,Flow.Linear.sequence,collect_eq] at run
    cases h : ModuleDeferredGraph.collect p {} p.root.edges [] with
    | none => rw [h] at run; cases run
    | some names =>
      rw [h] at run
      exact ⟨names,rfl,n,Flow.Linear.trace_iff.mpr run⟩
  · rintro ⟨names,found,n,trace⟩
    refine ⟨n,?_⟩
    rw [prepare,Flow.Linear.sequence,collect_eq,found]
    exact Flow.Linear.trace_iff.mp trace

theorem scheduled_iff {jobs : List Job} :
    Scheduled p jobs s ↔
      ∃ names mid, ModuleDeferredGraph.collect p {} p.root.edges [] = some names ∧
        Walks p {} (visits names []) mid ∧ Drained mid jobs s := by
  constructor
  · rintro ⟨n,first,h⟩
    obtain ⟨init,ran⟩ := LinearJobs.trace_iff.mp h
    obtain ⟨names,hit,walked⟩ := prepared.mp ⟨n,init⟩
    exact ⟨names,first,hit,walked,drained_iff.mpr ran⟩
  · rintro ⟨names,first,hit,walked,ran⟩
    obtain ⟨n,init⟩ := prepared.mpr ⟨names,hit,walked⟩
    exact ⟨n,first,LinearJobs.trace_iff.mpr ⟨init,drained_iff.mp ran⟩⟩

theorem initial_iff : Initial p s ↔ ModuleDeferredGraph.Initial p s := by
  constructor
  · rintro ⟨jobs,h⟩
    obtain ⟨_,_,found,walked,drain⟩ := scheduled_iff.mp h
    exact .ready found (walks_iff.mp walked) (drains_iff.mp ⟨jobs,drain⟩)
  · intro h
    cases h with
    | ready found walked drain =>
      obtain ⟨js,ran⟩ := drains_iff.mpr drain
      exact ⟨js,scheduled_iff.mpr ⟨_,_,found,walks_iff.mpr walked,ran⟩⟩

theorem Scheduled.unique {left right : List Job} (a : Scheduled p left s) (b : Scheduled p right t) :
    left = right ∧ s = t := by
  obtain ⟨_,_,names,x,first⟩ := scheduled_iff.mp a
  obtain ⟨_,_,other,y,second⟩ := scheduled_iff.mp b
  cases Option.some.inj (names.symm.trans other)
  cases Flow.WorkStack.unique x y
  exact ((drained_iff.mp first).1.deterministic (drained_iff.mp second).1)

end JsProof.Test262.ModuleDeferredGraphComposition
