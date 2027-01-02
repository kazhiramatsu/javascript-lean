import JModelIteratorActionsRequest

/-!
Each accepted item increments the result counter before comparing the value. Exhaustion and a thrown step do not run the counter body. Every recursive call sees the latest observer state.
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

open Flow.Linear (update update_eq)

def observe (v : V) : Code Memory Unit :=
  (update fun h => IteratorTrace.bump h (some "resultCount")).bind fun _ =>
    .read fun t => fetch (localValue t "resultCount") fun c =>
      insist (Test262.Properties.same v c) (.done ())

theorem observe_eq (v : V) (h : Memory) :
    store (observe v) h = IteratorCounter.observe h v := by
  rw [observe,store_then,update_eq,IteratorCounter.observe]
  apply continue_eq
  intro t
  rw [store_read,store_fetch]
  apply continue_eq
  intro c
  rw [store_test]
  rfl

theorem checked {v : V} (ran : Ends (observe v) h () u) :
    IteratorTrace.bump h (some "resultCount") = some u ∧ localValue u "resultCount" = some v := by
  rw [relation,store_iff,observe_eq] at ran
  exact IteratorCounter.observed ran

def visit (a : Actions) (r : Record) : Nat → Code Memory Unit
  | 0 => .blocked "iterator traversal exceeded the bound"
  | n+1 =>
    (Flow.TypedSequence.advance (driver a) r).bind fun event => .read fun t =>
      insist (!(data t).invalid) <|
        match event with
        | .exhausted => .done ()
        | .failed .. => .blocked "unexpected iterator failure"
        | .item v => (observe v).bind fun _ => visit a r n

theorem visit_eq (a : Actions) (r : Record) (fuel : Nat) (h : Memory) :
    store (visit a r fuel) h = IteratorCounter.visit a r fuel h := by
  induction fuel generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [visit,store_bind,Flow.TypedSequence.advance_effect,IteratorCounter.visit]
    apply continue_eq
    rintro ⟨step,t⟩
    rw [store_read,store_test]
    apply continue_eq
    rintro ⟨⟩
    cases step with
    | item v =>
      dsimp only
      rw [store_then,observe_eq]
      apply continue_eq
      exact ih
    | _ => rfl

theorem visits {n : Nat} (ran : Ends (visit a r n) h () u) : IteratorCounter.Visited a r h u := by
  rw [relation,store_iff,visit_eq] at ran
  exact IteratorCounter.visited ran

end JsProof.JSCert.Registered.IteratorActions
