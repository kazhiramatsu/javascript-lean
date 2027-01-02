import JModelIteratorRelayAllocate

/-!
Resolve all three method identities on the heap that exists before the wrapper proxy is allocated.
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
open IteratorRelay (method)
open IteratorTrapVM (observe wrap)
open IteratorStream (iteratorKey)

def enclose (c : Observer) (m : Mode) (n i : Nat) : Code Memory IteratorRelay.State :=
  .read fun h =>
    fetch (method h i nextKey) fun
      | none => .blocked "missing next method"
      | some fn => fetch (method h i iteratorKey) fun identity =>
        fetch (method h i returnKey) fun leave =>
          (wrap c i).bind fun g => .done ⟨g,m,n,fn,identity,leave⟩

def setup (m : Mode) (n : Nat) : Code Memory IteratorRelay.State :=
  observe.bind fun c => (source m).bind fun i => enclose c m n i

theorem enclose_eq (c : Observer) (m : Mode) (n i : Nat) (t : Memory) :
    effect (enclose c m n i) t = (do
      let some fn ← method t i nextKey | none
      let opt ← method t i iteratorKey
      let leave ← method t i returnKey
      let (g,u) := IteratorTrap.wrap c t i
      return (⟨g,m,n,fn,opt,leave⟩,u)) := by
  rw [enclose,effect,Flow.Linear.lookup]
  cases method t i nextKey with
  | none => rfl
  | some next =>
    cases next with
    | none => rfl
    | some fn =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.lookup]
      cases method t i iteratorKey with
      | none => rfl
      | some identity =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [Flow.Linear.lookup]
        cases method t i returnKey <;> rfl

theorem setup_eq (m : Mode) (n : Nat) :
    effect (setup m n) IteratorFrom.initial = IteratorRelay.setup m n := by
  rw [setup,sequence]
  have obs : effect observe IteratorFrom.initial = some (IteratorTrap.observe IteratorFrom.initial) :=
    rfl
  rw [obs,IteratorRelay.setup]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,source_eq]
  cases m with
  | bind _ => exact enclose_eq _ _ _ _ _
  | relay =>
    apply continue_eq
    rintro ⟨i,t⟩
    exact enclose_eq _ _ _ _ _

theorem setup_iff :
    Ends (setup mode n) IteratorFrom.initial s t ↔ IteratorRelay.setup mode n = some (s,t) := by
  rw [relation,Flow.Linear.runs_iff,setup_eq]

end JsProof.JSCert.Registered.IteratorForwarding
