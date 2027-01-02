import JModelIteratorActionsRequest
import JModelIteratorEagerRun

/-!
Run the captured cursor with the script budget and a live accumulator. A callback must leave the observer in a valid state, and eager completion must supply a value.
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

open IteratorBoxing (prepare prepare_eq)

def consume (a : Actions) (r : Record) (op : Iteration.Eager.Op) : Code Memory V :=
  (EagerPlan.drive (core a) r 24 ⟨op,0⟩).bind fun
    | .normal (.value v) => .read fun z => insist (!(data z).invalid) (.done v)
    | _ => .blocked "expected normal eager completion"

theorem consume_eq (a : Actions) (r : Record) (op : Iteration.Eager.Op) (h : Memory) :
    effect (consume a r op) h = IteratorCounter.consume a r h op := by
  rw [consume,sequence,EagerPlan.drive_eq,IteratorCounter.consume]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal v =>
    cases v with
    | value v => dsimp only; rw [effect,Flow.Linear.test]; rfl
    | _ => rfl
  | _ => rfl

theorem consumed {op : Iteration.Eager.Op} {v : V} (ran : Ends (consume a r op) h v u) :
    (data u).invalid = false ∧ ∃ n, n ≤ 24 ∧
    Iteration.Eager.Reaches (core a) r h ⟨op,0⟩ n (.normal (.value v),u) := by
  rw [relation,Flow.Linear.runs_iff,consume_eq] at ran
  exact IteratorCounter.consumed ran

def effects (g : Source) (xs : List Datum) : Code Memory Unit :=
  (emit (fun h : Memory => h.allocate IteratorStream.fresh)).bind fun log =>
    (FromClient.instantiate g).bind fun
      | .object id =>
        (emit (fun t : Memory => t.allocate func)).bind fun fn =>
          let actions := IteratorInner.mapActions fn (IteratorCounter.push log)
          (prepare actions .forEach id fn).bind fun captured =>
            (consume actions captured (.forEach fn)).bind fun
              | .primitive .undef => .read fun z =>
                insist (decide (IteratorStream.readArray z log = some (xs.map Objects.Value.primitive)))
                  (.done ())
              | _ => .blocked "forEach must return undefined"
      | _ => .blocked "expected a receiver"

theorem effects_eq (g : Source) (xs : List Datum) :
    store (effects g xs) initial = IteratorCounter.effects g xs := by
  rw [effects,store_bind,emit_effect,IteratorCounter.effects]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [store_bind,FromClient.instantiate_eq]
  apply continue_eq
  rintro ⟨v,t⟩
  cases v with
  | object id =>
    dsimp only
    rw [store_bind,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [store_bind,prepare_eq]
    apply continue_eq
    rintro ⟨r,z⟩
    rw [store_bind,consume_eq]
    apply continue_eq
    rintro ⟨ret,b⟩
    cases ret with
    | primitive d =>
      cases d with
      | undef => dsimp only; rw [store_read,store_test]; rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

end JsProof.JSCert.Registered.IteratorActions
