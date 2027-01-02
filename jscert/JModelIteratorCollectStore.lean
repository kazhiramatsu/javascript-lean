import JModelIteratorCollectOpen

/-!
The collector can pass the actual result address to an arbitrary postcondition. Dropping it after the final invalid-flag check retains the exact same store.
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

def observe (a : Actions) (calls : Hooks Cell) (base : ObjectId) (self : V)
    (budget : Nat) (k : ObjectId → Code Memory Unit) : Code Memory Unit :=
  (collect a calls base self budget).bind k

theorem observe_eq (a : Actions) (calls : Hooks Cell) (base : ObjectId) (self : V)
    (budget : Nat) (k : ObjectId → Code Memory Unit) (h : Memory) :
    store (observe a calls base self budget k) h = (do
      let (fn,t) ← IteratorBox.Driver.method a h base self
      let (id,u) := t.allocate IteratorStream.fresh
      let (r,b) ← IteratorBox.Driver.openRecord a u self fn
      let z ← Iteration.Collect.fill calls r id budget b 0
      guard (!(data z).invalid)
      store (k id) z) := by
  have shift {A B C : Type} (x : Option A) (f : A → Option B) (g : B → Option C) :
      ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by cases x <;> rfl
  rw [observe,store_bind,collect_eq,shift]
  apply continue_eq
  rintro ⟨fn,t⟩
  dsimp only
  rw [shift]
  apply continue_eq
  rintro ⟨r,b⟩
  rw [shift]
  apply continue_eq
  intro z
  rw [shift]
  rfl

def compare (a : Actions) (base : ObjectId) (self : V) (xs : List V) : Code Memory Unit :=
  observe a (driver a) base self 24 fun id => .read fun z =>
    insist (decide (IteratorStream.readArray z id = some xs)) (.done ())

theorem compare_eq (a : Actions) (base : ObjectId) (self : V) (xs : List V) (h : Memory) :
    store (compare a base self xs) h = IteratorBox.Driver.compare a h base self xs := by
  rw [compare,observe_eq,IteratorBox.Driver.compare]
  apply continue_eq
  rintro ⟨fn,t⟩
  dsimp only
  apply continue_eq
  rintro ⟨r,b⟩
  apply continue_eq
  intro z
  rw [store_read,store_test]
  rfl

end JsProof.JSCert.Registered.IteratorCollect
