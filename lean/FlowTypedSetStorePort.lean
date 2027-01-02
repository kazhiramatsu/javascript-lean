import FlowTypedTransferConvert
import Test262TypedSetStoreReceiver

/-! Array-like source copying. The successful conversion of a scalar
and the subsequent live-view check are different actions. A conversion
can detach the target, and its effects survive even when the write is
suppressed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetStoreComposition
open TypedSetStore
open Objects.TypedArrays (Element Capacity Witness)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open ByteConversions (Column)
open Objects.DataViews (History)

variable {e : Element} {f : Factory} {le : Bool} {w : Witness} {xs : Column}
  {es : Edits} {log prior : History}
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open TypedArrayStates (targetId)
open TypedPrimitiveComposition (after after_effect)
open TypedTransferPlans (raw raw_effect number number_effect)
open GeneratorMeta (V)
open Values (Datum)
variable {S : Type} {fire : Dispatcher (State S) Empty Empty} {a : Hooks S}
  {h t : Memory S} {k : Family} {big : Bool} {id i : Nat}

def store (i : Nat) (x : Datum) : Code (Memory S) (Objects.Completion Unit) :=
  .read fun h =>
    if h.extra.detached then .done (.normal ())
    else .write (recordEdit h ⟨i,x,x⟩) (.done (.normal ()))

theorem store_effect (i : Nat) (x : Datum) (h : Memory S) :
    effect (store i x) h = some (commit i x h) := by
  rw [store,effect,commit]
  cases h.extra.detached <;> rfl

def scalar (big : Bool) (i : Nat) (x : Datum) : Code (Memory S) (Objects.Completion Unit) :=
  fetch (TypedArrayWrite.scalar big x) fun
    | .normal d => store i d
    | .typeError => .done .typeError
    | .throwValue v => .done (.throwValue v)

theorem scalar_effect (big : Bool) (i : Nat) (x : Datum) (h : Memory S) :
    effect (scalar big i x) h = convert big i x h := by
  rw [scalar,convert]
  apply Flow.Linear.lookup_eq
  intro result
  cases result with
  | normal d => exact store_effect i d h
  | _ => rfl

def put (fire : Dispatcher (State S) Empty Empty) (a : Hooks S) (big : Bool)
    (id i : Nat) (v : V) : Code (Memory S) (Objects.Completion Unit) :=
  require (id = targetId) <| after (raw fire a.callable v) (scalar big i)

theorem put_effect (ok : Dispatches machine fire a.call) (big : Bool) (id i : Nat)
    (v : V) (h : Memory S) :
    effect (put fire a big id i v) h = a.put big h id i v := by
  rw [put,Flow.Linear.require_eq,Hooks.put]
  apply Flow.Linear.continue_eq
  intro _
  exact after_effect (raw_effect ok a.callable v h) (scalar_effect big i)

theorem detached (gone : h.extra.detached = true) (x : Datum) (i : Nat) :
    Trace (store i x) h (.normal ()) h := by
  rw [Trace,Flow.Linear.trace_iff,store_effect,commit,gone]
  rfl

def port (fire : Dispatcher (State S) Empty Empty) (a : Hooks S) (k : Family) :
    Flow.TypedTransfer.Port (State S) where
  fire := fire
  number := number fire a.callable
  box v := .action (fun h => box h v) "unsupported array-like source"
  put := put fire a (TypedSetGate.isBig k)
  copy _ _ _ _ := .blocked "unexpected typed source"

theorem models (ok : Dispatches machine fire a.call) (k : Family) (n : Nat) :
    Flow.TypedTransfer.Models (port fire a k) (ops k n a) :=
  ⟨ok,number_effect ok a.callable,fun _ _ => Flow.Linear.action _ _ _,
    put_effect ok (TypedSetGate.isBig k),fun _ _ _ _ _ => rfl⟩

end JsProof.Test262.TypedSetStoreComposition
