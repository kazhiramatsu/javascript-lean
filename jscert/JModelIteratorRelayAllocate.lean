import JModelIteratorTrapRealm
import JModelIteratorAdapterClass
import Test262IteratorRelay

/-!
The literal and class paths share a heap. Allocate the optional return method only on the literal path that supplies it.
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
open FromClient (allocate)
open IteratorAdapters (defineClass prototype instantiate install)

def literal (leave : Bool) : Code Memory ObjectId :=
  (allocate ordinaryFunction).bind fun next =>
    let ret := if leave then (allocate ordinaryFunction).bind fun i => .done (some i)
               else (.done none : Code Memory (Option ObjectId))
    ret.bind fun id =>
      let entries := match id with
      | none => []
      | some i => [(returnKey,Descriptor.fresh (.object i))]
      allocate {prototype := some root, properties := (nextKey,.fresh (.object next)) :: entries}

theorem literal_eq (b : Bool) (h : Memory) :
    effect (literal b) h = some (IteratorRelay.plain h b) := by
  cases b <;> rfl

def subclass : Code Memory ObjectId :=
  (defineClass true).bind fun cls => (prototype cls).bind fun proto => .read fun h =>
    fetch (h.node proto) fun o =>
      (install proto o true).bind fun _ => instantiate cls true

theorem subclass_eq (h : Memory) :
    effect subclass h = IteratorRelay.derived h := by
  rw [subclass,sequence,IteratorAdapters.define_eq,IteratorRelay.derived]
  apply continue_eq
  rintro ⟨cls,t⟩
  dsimp only
  rw [sequence,prototype,effect,Flow.Linear.lookup]
  cases IteratorShape.readPrototype t cls with
  | none => rfl
  | some proto =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    rw [Flow.Linear.lookup]
    cases t.node proto with
    | none => rfl
    | some o =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence]
      have step : effect (install proto o true) t =
          some ((IteratorAdapt.install t proto o true).2,(IteratorAdapt.install t proto o true).1) :=
        Flow.Linear.trace_iff.mp (IteratorAdapters.install_iff.mpr rfl)
      rw [step]
      exact IteratorAdapters.instance_eq' cls true _

def source : Mode → Code Memory ObjectId
  | .bind b => literal b
  | .relay => subclass

theorem source_eq (m : Mode) (h : Memory) :
    effect (source m) h = match m with
      | .bind leave => some (IteratorRelay.plain h leave)
      | .relay => IteratorRelay.derived h := by
  cases m with
  | bind _ => exact literal_eq _ _
  | relay => exact subclass_eq _

end JsProof.JSCert.Registered.IteratorForwarding
