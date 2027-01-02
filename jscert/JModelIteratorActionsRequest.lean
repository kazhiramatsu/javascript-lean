import JModelIteratorFrameReturn
import JModelIteratorCollectStore
import JModelIteratorFromInput
import JModelIteratorBoxStart
import Test262IteratorCounter

/-!
Calls on a helper first resolve the method in the live heap. A guarded action invokes next or return with its actual receiver, retaining both language failures and the post-call store.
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

def ask (a : Actions) (i : ObjectId) (q : Request) : Code Memory (Objects.Completion V) :=
  .read fun h => insist (decide (staticRead h i (property q) = some (.object (byRequest q)))) <|
    (IteratorFrames.dispatch (core a) i q).bind fun exit =>
      .read fun t => insist (!(data t).invalid) (.done exit)

theorem ask_eq (a : Actions) (i : ObjectId) (q : Request) (h : Memory) :
    effect (ask a i q) h = IteratorBox.Driver.ask a h i q := by
  rw [ask,effect,Flow.Linear.test,IteratorBox.Driver.ask]
  apply continue_eq
  rintro ⟨⟩
  have eq : (driver a).call (byRequest q) (.object i) [] h =
      IteratorStream.completed h (IteratorTrace.dispatch (core a) h i q) := by cases q <;> rfl
  rw [sequence,IteratorFrames.dispatch_eq,eq]
  cases IteratorTrace.dispatch (core a) h i q with
  | none => rfl
  | some z =>
    obtain ⟨exit,t⟩ := z
    dsimp only [Option.bind_eq_bind,Option.bind_some,IteratorStream.completed]
    rw [effect,Flow.Linear.test]
    rfl

theorem asked {q : Request} {exit : Objects.Completion V} (ran : Ends (ask a i q) h exit u) :
    Get (driver a).call h i (property q) (.object i) h.nodes.length
      (.normal (.object (byRequest q)),h) ∧
    IteratorTrace.Dispatched (core a) h i q (exit,u) ∧ (data u).invalid = false := by
  rw [relation,Flow.Linear.runs_iff,ask_eq] at ran
  exact IteratorBox.Driver.asked ran

def start (a : Actions) (i : ObjectId) : Code Memory Record :=
  (IteratorCollect.method a i (.object i)).bind fun fn =>
    IteratorCollect.openRecord a (.object i) fn

theorem start_eq (a : Actions) (i : ObjectId) (h : Memory) :
    effect (start a i) h = IteratorCounter.start a i h := by
  rw [start,sequence,IteratorCollect.method_eq,IteratorCounter.start]
  apply continue_eq
  rintro ⟨fn,t⟩
  exact IteratorCollect.open_eq _ _ _ _

end JsProof.JSCert.Registered.IteratorActions
