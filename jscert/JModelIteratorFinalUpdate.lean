import JModelIteratorFinalPrepare
import JModelIteratorObservedWrite

/-!
The count is read before the postfix write. Only 0 and 1 are admitted by this script family, and the increment must be exactly representable in binary64.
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
open IteratorRelease (counter update)
open IteratorObserved (put put_eq)

def load (i : ObjectId) : Code Memory Nat :=
  .read fun h => fetch (staticRead h i countKey) fun n =>
    if Properties.same n (indexValue 0) then .done 0
    else insist (Properties.same n (indexValue 1)) (.done 1)

theorem load_eq (i : ObjectId) (h : Memory) :
    effect (load i) h = (counter h i).map (fun n => (n,h)) := by
  rw [load,effect,Flow.Linear.lookup,counter]
  cases staticRead h i countKey with
  | none => rfl
  | some n =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases Properties.same n (indexValue 0) with
    | true => rfl
    | false => cases Properties.same n (indexValue 1) <;> rfl

def change (i : ObjectId) : Finalizer → Code Memory Unit
  | .absent => .blocked "no finalizer"
  | .flag field _ => put i closedKey (on field.write)
  | .count => (load i).bind fun n => put i countKey (indexValue (n+1))

theorem change_eq (i : ObjectId) (f : Finalizer) (h : Memory) :
    store (change i f) h = update h i f := by
  cases f with
  | absent => rfl
  | flag => exact put_eq _ _ _ _
  | count =>
    rw [change,store_bind,load_eq,update]
    cases counter h i with
    | none => rfl
    | some n => exact put_eq i countKey (indexValue (n+1)) h

theorem change_iff : Ends (change i f) h () t ↔ update h i f = some t := by
  rw [relation,store_iff,change_eq]

theorem count (ran : Ends (change i .count) h () t) :
    ∃ n, n ≤ 1 ∧ IteratorApply.Read IteratorTrace.call h i countKey (indexValue n) ∧
      Ends (put i countKey (indexValue (n+1))) h () t ∧
      (Values.Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
      (Values.Number.ofNat (n+1)).finiteUnits = some (false,(n+1)*2^1074) := by
  obtain ⟨n,bound,got,wrote,exactly⟩ := IteratorRelease.incremented (change_iff.mp ran)
  exact ⟨n,bound,IteratorApply.read_iff.mpr got,IteratorObserved.put_iff.mpr wrote,exactly⟩

end JsProof.JSCert.Registered.IteratorFinalizers
