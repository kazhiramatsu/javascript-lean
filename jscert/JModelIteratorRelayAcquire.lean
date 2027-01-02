import JModelIteratorRelayDispatch

/-!
Exhibit the intermediate heaps at entry lookup, optional method call, next lookup, prototype test and final fresh wrapper allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorForwarding
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph)
open IteratorInputs (hooks)
open IteratorShape (ordinaryFunction fromId)
open IteratorProxy (Trap Models)
open IteratorRelay (Mode)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.From (Handle)
open Iteration.Helper (Request)
open IteratorFrom (cfg)
variable {c : Observer} {g : Graph} {s : IteratorRelay.State} {mode : Mode}
  {w : Handle} {p : IteratorRelay.Program} {fixed : Bool} {q : Request} {qs : List Request}
open IteratorRelay (ops access)
open Iteration

def box (i : ObjectId) (fn : V) : Code Memory Handle :=
  (FromClient.allocate {prototype := some cfg.wrapperProto}).bind fun id =>
    .done ⟨id,some ⟨i,fn⟩⟩

theorem boxed {fn : V} :
    Ends (box i fn) h w t ↔ Iteration.From.wrap cfg h ⟨i,fn⟩ = (w,t) := by
  rw [relation,Flow.Linear.runs_iff]
  exact ⟨fun ok => Option.some.inj ok,fun ok => congrArg some ok⟩

def Opening (s : IteratorRelay.State) (h : Memory) (w : Handle) (z : Memory) :=
  let i := s.graph.proxy
  ∃ got after j t fn u before,
    Ends (read s i (.symbol cfg.symbol)) h got after ∧
    Ends (start s i got) after (.normal j) t ∧
    Ends (read s j nextKey) t (.normal fn) u ∧
    Ends (inherits s j cfg.iterProto) u false before ∧
    Ends (box j fn) before w z

theorem opening_iff :
    Opening s h w t ↔ ProxyFrom.Wrapped (access s) (ops s) cfg h s.graph.proxy w t := by
  constructor
  · rintro ⟨got,after,j,u,fn,z,before,read1,enter,read2,test,made⟩
    rw [relation,Flow.Linear.runs_iff,read_eq] at read1 read2
    rw [relation,Flow.Linear.runs_iff,started,Option.some.injEq] at enter
    rw [relation,Flow.Linear.runs_iff,inherits_eq] at test
    exact ⟨(got,after),j,u,fn,z,before,read1,enter,read2,test,boxed.mp made⟩
  · rintro ⟨⟨got,after⟩,j,u,fn,z,before,read1,enter,read2,test,made⟩
    refine ⟨got,after,j,u,fn,z,before,?_,?_,?_,?_,boxed.mpr made⟩
    · rw [relation,Flow.Linear.runs_iff,read_eq]; exact read1
    · rw [relation,Flow.Linear.runs_iff,started,Option.some.injEq]; exact enter
    · rw [relation,Flow.Linear.runs_iff,read_eq]; exact read2
    · rw [relation,Flow.Linear.runs_iff,inherits_eq]; exact test

theorem allocation (ran : Opening s h w t) :
    ∃ j fn before, Ends (box j fn) before w t ∧ w.slot = some ⟨j,fn⟩ ∧ before.node w.id = none ∧
      t.node w.id = some {prototype := some cfg.wrapperProto} ∧
      (∀ i o, before.node i = some o → t.node i = some o) := by
  obtain ⟨_,_,j,_,fn,_,before,_,_,_,_,made⟩ := ran
  cases boxed.mp made
  exact ⟨j,fn,before,made,rfl,before.allocate_fresh {prototype := some cfg.wrapperProto},
    before.node_allocate {prototype := some cfg.wrapperProto},
    fun _ _ found => Heap.allocate_preserves found {prototype := some cfg.wrapperProto}⟩

end JsProof.JSCert.Registered.IteratorForwarding
