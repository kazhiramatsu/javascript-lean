import JModelIteratorActionsObserve

/-!
Initialize each distinct array item at its own index, before allocating the actual array. Read and invoke its iterator method on that array, then initialize the count before creating the separate seed object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorActions
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorBox.Driver (Actions core driver byRequest property)
open IteratorStream (Source)
open IteratorPlan (Method staticRead)
open IteratorFrom (initial func)
open Iteration.Helper (Request)
open GeneratorMeta (V key)
open Keyed.Constructor (nextKey valueKey doneKey)
open Values (Datum Number)
variable {a : Actions} {i j : ObjectId} {h u : Memory} {r : Record}

open IteratorCounter (Item atom counter)
open IteratorInner.ValuesPath (actions)
abbrev Triple := ObjectId × ObjectId × ObjectId

def items : Nat → List Item → Code Memory (List V)
  | _,[] => .done []
  | n,x::xs => (emit fun h => atom h n x).bind fun v =>
      (items (n+1) xs).bind fun vs => .done (v::vs)

theorem items_eq (n : Nat) (xs : List Item) (h : Memory) :
    effect (items n xs) h = some (IteratorCounter.elements h n xs) := by
  induction xs generalizing n h with
  | nil => rfl
  | cons x xs ih =>
    rw [items,sequence,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

def load (xs : List Item) (n : Number) : Code Memory Triple :=
  (items 0 xs).bind fun vs =>
    fetch (Arrays.literal (some IteratorTrace.arrayProto) (vs.map some)) fun obj =>
      (emit (fun h : Memory => h.allocate obj)).bind fun arr =>
        (IteratorCollect.method actions arr (.object arr)).bind fun fn =>
          (emit ((driver actions).call fn (.object arr) [])).bind fun
            | .normal (.object it) =>
              .read fun u => .write (counter u "assertionCount" n) <|
                (emit (fun t : Memory => t.allocate {prototype := some root})).bind fun seed =>
                  .done (arr,it,seed)
            | _ => .blocked "expected an array iterator"

theorem load_eq (xs : List Item) (n : Number) :
    effect (load xs n) initial = (IteratorCounter.load xs n).map
      (fun (arr,it,seed,h) => ((arr,it,seed),h)) := by
  rw [load,sequence,items_eq,IteratorCounter.load]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [Flow.Linear.lookup]
  apply ConcatPlan.bind_map
  intro obj
  rw [sequence,emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,IteratorCollect.method_eq]
  apply ConcatPlan.bind_map
  rintro ⟨fn,t⟩
  rw [sequence,emit_effect]
  cases (driver actions).call fn _ [] t with
  | mk exit z =>
    cases exit with
    | normal v => cases v <;> rfl
    | _ => rfl

end JsProof.JSCert.Registered.IteratorActions
