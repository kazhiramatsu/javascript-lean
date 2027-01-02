import JModelIteratorThrownHeritage
import JModelIteratorClassFieldRun
import Test262IteratorProxyValue

/-!
Derive the custom error class before the iterator constructor. A call to next allocates the target, handler, trap and proxy in that order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorValueFailure
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorProxyValue (Trap Layout layout getKey errorId customId home ops proxy)
open IteratorInputs (userNext callback)
open IteratorClosure (on realm)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (doneKey valueKey)
open Iteration (Record)
open IteratorClassFields (Plain)
variable {p : IteratorProxyValue.Program} {spec : Trap} {l : Layout}
  {r : Record} {err : ObjectId} {out : Objects.Completion V}
open FromClient (allocate)
open IteratorProxyValue (field)

theorem inherited : Ends IteratorThrown.subclass realm customId home :=
  IteratorThrown.selected.mpr rfl

def setup (p : IteratorProxyValue.Program) : Code Memory ObjectId :=
  IteratorThrown.subclass.bind fun _ => IteratorClassFields.prepare (field p)

theorem setup_iff :
    Ends (setup p) realm i t ↔ IteratorClosure.Prepared home (field p) i t := by
  rw [setup,AsyncMachine.bind]
  constructor
  · rintro ⟨actual,h,made,ran⟩
    cases Option.some.inj ((Flow.Linear.trace_iff.mp inherited).symm.trans
      (Flow.Linear.trace_iff.mp made))
    exact IteratorClassFields.prepared_iff.mp ran
  · intro ok
    exact ⟨_,_,inherited,IteratorClassFields.prepared_iff.mpr ok⟩

def result (done : Bool) : Code Memory ObjectId :=
  (allocate {prototype := some root,properties := [(doneKey,.fresh (on done))]}).bind fun _ =>
    let blank : Objects.Object := {prototype := some root}
    (allocate blank).bind fun handler =>
      (allocate ordinaryFunction).bind fun trap => .read fun h =>
        .write (h.setNode handler (blank.put getKey (.fresh (.object trap)))) (allocate {})

theorem result_eq (done : Bool) (h : Memory) :
    effect (result done) h = some (IteratorProxyValue.allocate h done) := rfl

theorem fresh {d : Bool} (ran : Ends (result d) h i t) :
    i = (layout h).result ∧ (layout h).target ≠ i ∧ (layout h).handler ≠ i ∧
      (layout h).fn ≠ i ∧ t.nodes.length = h.nodes.length + 4 := by
  rw [relation,Flow.Linear.runs_iff,result_eq,Option.some.injEq] at ran
  obtain ⟨same,a,b,c⟩ := IteratorProxyValue.allocated ran
  refine ⟨same,a,b,c,?_⟩
  cases ran
  dsimp only [IteratorProxyValue.allocate, Heap.allocate, Heap.setNode]
  simp only [List.length_append,List.length_set,List.length_cons,List.length_nil]

end JsProof.JSCert.Registered.IteratorValueFailure
