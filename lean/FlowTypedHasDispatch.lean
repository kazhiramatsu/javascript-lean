import Test262TypedHas
import FlowTypedStoragePresence
import FlowTypedPresenceRun
import FlowTypedWindowLookup

/-! The parent may be a proxy. Consult it only on a missing ordinary
own key. Every numeric key, valid or otherwise, terminates locally. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHasComposition
open TypedHas
open TypedArrayIndex (Snapshot Classified)
open Objects (Heap Key ObjectId)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
open GeneratorMeta (key flag V)
open Flow.Linear (Code effect machine fetch)
open DataViewFlow (Trace)
variable {a : Snapshot} {p : TypedHas.Program} {h t : H}
  {e : Element} {f : Factory}
open Objects.Proxies.Presence (Hooks)
open Flow.ProxyPresence (Models Methods dispatch dispatch_iff)
open TypedArrayIndexComposition (descriptor descriptor_eq)
variable {S : Type}

def inspectKey (op : Hooks S) (m : Methods S Empty Empty) (a : Snapshot) (k : Key) :
    Code (Heap S) (Objects.Completion Bool) :=
  fetch (TypedArrayIndex.route k) fun
    | .numeric n =>
      Flow.Linear.ask (descriptor a n) fun d => .done (.normal d.isSome)
    | .ordinary =>
      .read fun s => fetch (s.node a.record.id) fun o =>
        if (o.own k).isSome then .done (.normal true)
        else match o.prototype with
          | none => .done (.normal false)
          | some j => dispatch op m j k

theorem inspect_eq {op : Hooks S} {m : Methods S Empty Empty} (ok : Models machine m op)
    (a : Snapshot) (k : Key) (s : Heap S) :
    effect (inspectKey op m a k) s = TypedHas.run op a s k := by
  rw [inspectKey,TypedHas.run]
  cases TypedArrayIndex.route k with
  | none => rfl
  | some r =>
    cases r with
    | numeric n =>
      dsimp only [fetch]
      rw [Flow.Linear.ask_eq,descriptor_eq]
      rfl
    | ordinary =>
      dsimp only [Bind.bind,Option.bind,fetch,effect]
      cases s.node a.record.id with
      | none => rfl
      | some o =>
        dsimp only
        split
        · rfl
        · cases o.prototype with
          | none => rfl
          | some j => exact Flow.Linear.effect_of_implements (dispatch_iff ok j k) s

theorem inspect_iff {op : Hooks S} {m : Methods S Empty Empty} (ok : Models machine m op)
    {s u : Heap S} {k : Key} {out : Objects.Completion Bool} :
    Trace (inspectKey op m a k) s out u ↔ TypedHas.run op a s k = some (out,u) := by
  rw [Trace,Flow.Linear.trace_iff,inspect_eq ok]

theorem local_index {op : Hooks S} {m : Methods S Empty Empty} {s : Heap S}
    {n : Values.Number} {k : Key} (numeric : Classified k (.numeric n)) :
    Trace (inspectKey op m a k) s (.normal (a.descriptor n).isSome) s := by
  rw [Trace,Flow.Linear.trace_iff,inspectKey,numeric.run]
  dsimp only [fetch]
  rw [Flow.Linear.ask_eq,descriptor_eq]
  rfl

end JsProof.Test262.TypedHasComposition
