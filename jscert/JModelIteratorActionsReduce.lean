import JModelIteratorActionsLoad
import JModelIteratorActionsEager

/-!
The callback receives the latest accumulator and index. After reduction, read the final element via the predecessor calculation, compare it with the result and read the length again after looking up the assertion counter.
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

open IteratorCounter (Item before calls)
open IteratorInner.ValuesPath (actions)
open IteratorBoxing (prepare prepare_eq)

def fold (array it seed : ObjectId) : Code Memory V :=
  (emit (fun h : Memory => h.allocate func)).bind fun fn =>
    let full := IteratorInner.extend (calls array seed fn) actions
    (prepare full .reduce it fn).bind fun r =>
      consume full r (.reduce fn (some (.object seed)))

theorem fold_eq (array it seed : ObjectId) (h : Memory) :
    effect (fold array it seed) h = IteratorCounter.fold array it seed h := by
  rw [fold,sequence,emit_effect,IteratorCounter.fold]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,prepare_eq]
  apply continue_eq
  rintro ⟨r,t⟩
  exact consume_eq _ _ _ _

def verify (array : ObjectId) (v : V) : Code Memory Unit :=
  .read fun h => fetch (staticRead h array Assign.lengthKey) fun
    | .primitive (.number n) => fetch (before h array n) fun expected =>
      insist (Test262.Properties.same v expected) <|
        .read fun t => fetch (localValue t "assertionCount") fun count =>
          fetch (staticRead t array Assign.lengthKey) fun again =>
            insist (Test262.Properties.same count again) (.done ())
    | _ => .blocked "expected a numeric array length"

theorem verify_eq (array : ObjectId) (v : V) (h : Memory) :
    store (verify array v) h = IteratorCounter.verify array v h := by
  rw [verify,store_read,store_fetch,IteratorCounter.verify]
  apply continue_eq
  intro val
  cases val with
  | primitive d =>
    cases d with
    | number n =>
      dsimp only
      rw [store_fetch]
      apply continue_eq
      intro expected
      rw [store_test]
      apply continue_eq
      rintro ⟨⟩
      rw [store_read,store_fetch]
      apply continue_eq
      intro count
      rw [store_fetch]
      apply continue_eq
      intro second
      rw [store_test]
      rfl
    | _ => rfl
  | _ => rfl

def reduce (xs : List Item) (n : Number) : Code Memory Unit :=
  (load xs n).bind fun (array,it,seed) =>
    (fold array it seed).bind fun v => verify array v

theorem reduce_eq (xs : List Item) (n : Number) :
    store (reduce xs n) initial = IteratorCounter.reduce xs n := by
  rw [reduce,store_bind,load_eq,IteratorCounter.reduce]
  cases IteratorCounter.load xs n with
  | none => rfl
  | some x =>
    obtain ⟨arr,it,seed,h⟩ := x
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [store_bind,fold_eq]
    apply continue_eq
    rintro ⟨v,t⟩
    exact verify_eq _ _ _

end JsProof.JSCert.Registered.IteratorActions
