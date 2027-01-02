import JModelIteratorProxyLeave
import FlowTypedSequencePush
import Test262IteratorObserver

/-!
The observer writes into a real log array. Its first placement uses the previous length and the final resize occurs before the next operation can read the log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ProxyObserver
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag ascii)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg func returnFn)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assignment.Closing (returnKey)
open IteratorObserver (Setup ops proxy)
abbrev Subject := IteratorObserver.Context

def event (log : ObjectId) (op : String) (name : Values.Text) (k : Key) : Code Memory Unit :=
  fetch (IteratorObserver.property name k) fun label =>
    TypedSequencePlans.push log [.primitive (.text (ascii op ++ [32] ++ label))]

theorem event_eq (log : ObjectId) (op : String) (name : Values.Text) (k : Key) (h : Memory) :
    store (event log op name k) h = IteratorObserver.event h log op name k := by
  rw [event,store_fetch,IteratorObserver.event]
  apply continue_eq
  intro label
  exact TypedSequencePlans.push_store _ _ _

theorem emitted {log : ObjectId} {op : String} {name : Values.Text} {k : Key} {h z : Memory}
    (ran : Ends (event log op name k) h () z) :
    ∃ label o n, IteratorObserver.property name k = some label ∧ h.node log = some o ∧
      Arrays.lengthOf o = some (n,true) ∧
      Iteration.Append.Executes h
        (ArrayEnds.insert log n n [.primitive (.text (ascii op ++ [32] ++ label))]).script z := by
  rw [relation,store_iff,event_eq] at ran
  exact IteratorObserver.emitted ran

abbrev Action := Code Memory (Objects.Completion V)

def complete (act : Action) : Action := Flow.Linear.onBlocked act (emit IteratorTrace.stuck)

theorem complete_eq (act : Action) (h : Memory) :
    effect (complete act) h = some (IteratorStream.completed h (effect act h)) := by
  rw [complete,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect]
  cases effect act h <;> rfl

theorem supported {act : Action} {h t : Memory} {r : Objects.Completion V}
    (ran : Ends (complete act) h r t) (clean : (data t).invalid = false) :
    Ends act h r t := by
  rw [relation,Flow.Linear.runs_iff,complete_eq] at ran
  rw [relation,Flow.Linear.runs_iff]
  have equal := Option.some.inj ran
  have valid : (data (IteratorStream.completed h (effect act h)).2).invalid = false := by
    rw [equal]
    exact clean
  exact (IteratorStream.complete_ok valid).trans (congrArg some equal)

end JsProof.JSCert.Registered.ProxyObserver
