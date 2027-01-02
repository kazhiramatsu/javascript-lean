import JModelIteratorApplyHelper
import JModelIteratorLimitClass

/-!
An object result that is present for every getter policy must come from a data descriptor. This fact recovers the executable prototype lookup from the original class setup relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConsumerVM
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
open IteratorApply (Env)
open IteratorInputs (userNext)
open IteratorPlan (hidden iterProto)
open IteratorConsumer (Mode Receiver plain mapper)
open Keyed.Constructor (nextKey valueKey)
variable {fn : ObjectId} {cls : Option ObjectId} {v : V} {recv : Receiver}

theorem static_object {S : Type} {src : Heap S} {name : Key} {target obj : ObjectId} :
    (∀ op : Calls S, Get op src target name (.object target) src.nodes.length
      (.normal (.object obj),src)) ↔ staticRead src target name = some (.object obj) := by
  constructor
  · intro all
    obtain ⟨found,search,read⟩ := all fun _ _ _ h => (.typeError,h)
    rw [staticRead,search.run]
    cases found with
    | none => cases read
    | some field =>
      obtain ⟨holder,desc⟩ := field
      cases desc with
      | data => cases read; rfl
      | accessor g s e c => cases g <;> cases read
  · exact IteratorPlan.static_get

theorem static_prototype {obj : ObjectId} :
    (∀ op : Calls Cell, Get op h i (key "prototype") (.object i) h.nodes.length
      (.normal (.object obj),h)) ↔ IteratorShape.readPrototype h i = some obj := by
  refine ⟨fun all => ?_,IteratorShape.readPrototype_ok⟩
  rw [IteratorShape.readPrototype,static_object.mp all]
  rfl

def beginClass : Code Memory ObjectId :=
  FromClient.derive.bind fun c => .read fun mem =>
    fetch (IteratorShape.readPrototype mem c) fun p =>
      fetch (mem.node p) fun o =>
        .write (mem.setNode p (o.put nextKey (hidden userNext))) (.done c)

def start : Mode → Code Memory (Option ObjectId)
  | .mapped => .done none
  | .reduced => beginClass.bind fun c => .done (some c)

theorem start_eq (m : Mode) : effect (start m) IteratorInputs.start = IteratorConsumer.start m := by
  cases m with
  | mapped => rfl
  | reduced =>
    rw [start,sequence,beginClass,sequence,FromClient.derive_eq,IteratorConsumer.start]
    cases IteratorShape.derive IteratorInputs.start with
    | none => rfl
    | some w =>
      obtain ⟨c,t⟩ := w
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect,Flow.Linear.lookup]
      cases IteratorShape.readPrototype t c with
      | none => rfl
      | some p =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [Flow.Linear.lookup]
        cases t.node p <;> rfl

theorem start_iff {m : Mode} :
    Ends (start m) IteratorInputs.start cls h ↔ IteratorConsumer.Started m cls h := by
  rw [relation,Flow.Linear.runs_iff,start_eq]
  refine ⟨IteratorConsumer.started,?_⟩
  cases m with
  | mapped => rintro ⟨rfl,rfl⟩; rfl
  | reduced =>
    rintro ⟨c,t,p,obj,rfl,derived,read,node,rfl⟩
    rw [IteratorConsumer.start,IteratorShape.derived_iff.mpr derived]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [static_prototype.mp read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [node]
    rfl

end JsProof.JSCert.Registered.IteratorConsumerVM
