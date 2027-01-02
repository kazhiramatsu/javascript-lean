import JModelIteratorConcatScan
import JModelIteratorActionsFilter

/-!
Filter construction captures the predicate from the allocated function and initializes the two counters on the appropriate sides of helper creation. A separate next call inspects both fields of its result.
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

open IteratorCounter (Filter counter predicate)
open IteratorBoxing (prepare prepare_eq helper)

def create (test : Filter) : Code Memory (Actions × ObjectId) :=
  (FromClient.instantiate test.source).bind fun
    | .object id =>
      .read fun t => .write (counter t "predicateCalls" test.calls) <|
        (emit (fun b : Memory => b.allocate func)).bind fun fn =>
          let a := IteratorInner.mapActions fn (predicate test.test)
          (prepare a .filter id fn).bind fun r =>
            (helper r (.filter fn)).bind fun obj =>
              .read fun z => .write (counter z "resultCount" test.start) (.done (a,obj))
    | _ => .blocked "expected a filter receiver"

theorem create_eq (test : Filter) :
    effect (create test) initial = (IteratorCounter.create test).map
      (fun (a,i,h) => ((a,i),h)) := by
  rw [create,sequence,FromClient.instantiate_eq,IteratorCounter.create]
  apply ConcatPlan.bind_map
  rintro ⟨v,t⟩
  cases v with
  | object id =>
    dsimp only
    rw [effect,effect,sequence,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,prepare_eq]
    apply ConcatPlan.bind_map
    rintro ⟨r,b⟩
    rfl
  | _ => rfl

def actual (j : ObjectId) (value done : Datum) : Code Memory Unit :=
  .read fun z =>
    insist (decide (staticRead z j valueKey = some (.primitive value))) <|
      insist (decide (staticRead z j doneKey = some (.primitive done))) (.done ())

theorem actual_eq (j : ObjectId) (value done : Datum) (z : Memory) :
    store (actual j value done) z = (do
      guard (decide (staticRead z j valueKey = some (.primitive value)))
      guard (decide (staticRead z j doneKey = some (.primitive done)))
      return z) := by
  rw [actual,store_read,store_test]
  apply continue_eq
  rintro ⟨⟩
  rw [store_test]
  rfl

def filter (test : Filter) : Code Memory Unit :=
  (create test).bind fun (a,i) =>
    (start a i).bind fun r =>
      (visit a r 24).bind fun _ => .read fun u =>
        insist (decide (localValue u "resultCount" = some (.primitive test.observed))) <|
          (ask a i .next).bind fun
            | .normal (.object j) => actual j test.value test.done
            | _ => .blocked "expected a next result"

theorem filter_eq (test : Filter) :
    store (filter test) initial = IteratorCounter.filter test := by
  rw [filter,store_bind,create_eq,IteratorCounter.filter]
  cases IteratorCounter.create test with
  | none => rfl
  | some x =>
    obtain ⟨a,i,h⟩ := x
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [store_bind,start_eq]
    apply continue_eq
    rintro ⟨r,t⟩
    rw [store_then,visit_eq]
    apply continue_eq
    intro u
    rw [store_read,store_test]
    apply continue_eq
    rintro ⟨⟩
    rw [store_bind,ask_eq]
    apply continue_eq
    rintro ⟨exit,z⟩
    cases exit with
    | normal v =>
      cases v with
      | object j => exact actual_eq _ _ _ _
      | _ => rfl
    | _ => rfl

end JsProof.JSCert.Registered.IteratorActions
