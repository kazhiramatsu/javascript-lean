import JModelIteratorCollect
import Test262IteratorBoxCollect

/-!
A method lookup uses the object as base and the original value as receiver. Invoking the saved method and capturing its next property occur later, after any caller allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorCollect
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorBox.Driver (Actions driver)
open IteratorTrace (Cell Memory data)
open IteratorStream (iteratorKey)
open GeneratorMeta (V)

def method (a : Actions) (base : ObjectId) (self : V) : Code Memory ObjectId :=
  .read fun h =>
    (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch (driver a).call)
      base iteratorKey self h.nodes.length).bind fun
    | .normal (.object fn) => .read fun t => insist ((driver a).callable t fn) (.done fn)
    | _ => .blocked "expected a callable iterator method"

theorem method_eq (a : Actions) (base : ObjectId) (self : V) (h : Memory) :
    effect (method a base self) h = IteratorBox.Driver.method a h base self := by
  rw [method,effect,sequence,Flow.Linear.effect_of_implements
      (Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches (driver a).call) _ _ _ _),
      IteratorBox.Driver.method]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal v =>
    cases v with
    | object fn => dsimp only; rw [effect,Flow.Linear.test]; rfl
    | _ => rfl
  | _ => rfl

def openRecord (a : Actions) (self : V) (fn : ObjectId) : Code Memory Record :=
  (emit ((driver a).call fn self [])).bind fun
    | .normal (.object id) => (Flow.TypedSequence.capture (driver a) id).bind fun
      | .normal record => .done record
      | _ => .blocked "iterator next lookup failed"
    | _ => .blocked "iterator method did not return an object"

theorem open_eq (a : Actions) (self : V) (fn : ObjectId) (h : Memory) :
    effect (openRecord a self fn) h = IteratorBox.Driver.openRecord a h self fn := by
  rw [openRecord,sequence,emit_effect,IteratorBox.Driver.openRecord]
  cases (driver a).call fn self [] h with
  | mk exit t =>
    cases exit with
    | normal v =>
      cases v with
      | object id =>
        have applied {A B : Type} (x : A) (k : A → Option B) : (some x >>= k) = k x := rfl
        rw [applied]
        dsimp only
        rw [sequence,Flow.TypedSequence.capture_effect]
        apply continue_eq
        rintro ⟨result,u⟩
        cases result <;> rfl
      | _ => rfl
    | _ => rfl

def collect (a : Actions) (calls : Hooks Cell) (base : ObjectId) (self : V) (budget : Nat) :
    Code Memory ObjectId :=
  (method a base self).bind fun fn =>
    (emit (fun t : Memory => t.allocate IteratorStream.fresh)).bind fun id =>
      (openRecord a self fn).bind fun r =>
        (fill calls r id budget 0).bind fun _ => .read fun z =>
          insist (!(data z).invalid) (.done id)

theorem collect_eq (a : Actions) (calls : Hooks Cell) (base : ObjectId) (self : V)
    (budget : Nat) (h : Memory) :
    effect (collect a calls base self budget) h = (do
      let (fn,t) ← IteratorBox.Driver.method a h base self
      let (id,u) := t.allocate IteratorStream.fresh
      let (r,b) ← IteratorBox.Driver.openRecord a u self fn
      let z ← Iteration.Collect.fill calls r id budget b 0
      guard (!(data z).invalid)
      return (id,z)) := by
  rw [collect,sequence,method_eq]
  apply continue_eq
  rintro ⟨fn,t⟩
  have applied {A B : Type} (x : A) (k : A → Option B) : (some x >>= k) = k x := rfl
  rw [sequence,emit_effect,applied,sequence,open_eq]
  dsimp only
  apply continue_eq
  rintro ⟨r,b⟩
  rw [Flow.Linear.resume,fill_eq]
  apply continue_eq
  intro z
  rw [effect,Flow.Linear.test]
  rfl

end JsProof.JSCert.Registered.IteratorCollect
