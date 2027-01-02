import JModelIteratorFinalReplay
import JModelIteratorFactoryCapture

/-!
Each test allocates a new receiver in the shared method heap. It observes initial fields before argument loading and helper creation, then runs a stateful event trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFinalizers
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorRelease (Spec Finalizer Reading Event Block countKey)
open IteratorPlan (Apply)
open IteratorObserved (Field Fields Received Failed Created)
open IteratorClosure (on closedKey)
open ArrayCallback (indexValue)
variable {f : Finalizer} {a : Apply} {b : Block} {spec : Spec} {c j : ObjectId}
  {q : Request} {fixed : Bool} {reading : Reading} {e : Event} {events : List Event}
  {s u z : IteratorRelease.State} {p : IteratorRelease.Program}
open IteratorFactories (load_iff)
open IteratorRelease (Ran context hooks)

def Action (fixed : Bool) (spec : Spec) (c : ObjectId) (h : Memory) (b : Block)
    (a : Apply) (z : IteratorRelease.State) :=
  ∃ i t arg j w, Ends (instanceOfClass c spec.finalizer) h i t ∧ Before fixed t i b ∧
    Ends (IteratorFactories.load a) t arg t ∧ Created fixed (context spec i a) a.method t i arg j w ∧
    Series.Path (Edge fixed (hooks spec i a) i j) ⟨w,none⟩ b.events z

theorem action_iff : Action false spec c h b a z ↔ Ran spec c h b a z := by
  refine exists_congr fun i => exists_congr fun t => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr make_iff (and_congr ?_
      (and_congr load_iff (and_congr IteratorObserved.began trace_iff.symm)))
  exact ⟨fun ok r eq => read_iff.mp (ok r eq),fun ok r eq => read_iff.mpr (ok r eq)⟩

theorem action_checked :
    Action true spec c h b a z ↔ Test262.IteratorRelease.run spec c h b a = some z := by
  constructor
  · rintro ⟨i,t,arg,j,w,made,before,loaded,began,ran⟩
    rw [Test262.IteratorRelease.run,make_iff.mp made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [before_iff.mp before,show (guard (true = true) : Option Unit) = some () from rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [load_iff.mp loaded]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [IteratorObserved.begin_iff.mp began]
    exact trace_checked.mp ran
  · intro ok
    obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,before,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨arg,loaded,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨j,w⟩,began,ran⟩ := Assign.bind_some_iff.mp rest
    exact ⟨i,t,arg,j,w,make_iff.mpr made,before_iff.mpr (GeneratorMeta.guarded before),
      load_iff.mpr loaded,IteratorObserved.begin_iff.mpr began,trace_checked.mpr ran⟩

theorem weaken (ok : Action true spec c h b a z) : Action false spec c h b a z := by
  obtain ⟨i,t,arg,j,w,made,before,loaded,began,ran⟩ := ok
  exact ⟨i,t,arg,j,w,made,fun r eq op => IteratorObserved.weaken (before r eq op),
    loaded,IteratorObserved.created began,same_history ran⟩

end JsProof.JSCert.Registered.IteratorFinalizers
