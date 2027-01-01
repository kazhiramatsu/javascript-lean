import FlowLinearQuery
import Test262AsyncIteratorRejectSelect

/-! Iterator discovery first tests the asynchronous method. Only its
absence permits the synchronous method, and only two absent methods
permit array-like access. Throws and non-callable methods stop here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorRejectComposition
open AsyncIteratorReject
open Flow.Linear (isolate fetch insist)
open Flow.Linear.Query (Op eval)
open Objects Iteration
open IteratorCells (Memory plain)
open Assign (lengthKey indexKey)
open IteratorCells.Id (arrayProto)

def probe (h : Memory) (fallback : Bool) : Flow.Linear.Query.Op Origin :=
  fetch (method h .iterator) fun
    | .absent => fetch (arrayLike h fallback) .done
    | .failed site => .done site
    | .found fn => fetch (AsyncIteratorReject.begin h false fn) .done

theorem probe_eq (h : Memory) (fallback : Bool) :
    eval (probe h fallback) = syncProbe h fallback := by
  rw [probe,Flow.Linear.Query.lookup,syncProbe]
  cases method h .iterator with
  | none => rfl
  | some t =>
    cases t with
    | absent | found => exact Flow.Linear.Query.read _
    | failed => rfl

def discover (h : Memory) (fallback : Bool) : Flow.Linear.Query.Op Origin :=
  fetch (method h .asyncIterator) fun
    | .absent => probe h fallback
    | .failed site => .done site
    | .found fn => fetch (AsyncIteratorReject.begin h true fn) .done

theorem discover_eq (h : Memory) (fallback : Bool) :
    eval (discover h fallback) = select h fallback := by
  rw [discover,Flow.Linear.Query.lookup,AsyncIteratorReject.select]
  cases method h .asyncIterator with
  | none => rfl
  | some t =>
    cases t with
    | absent => exact probe_eq _ _
    | found => exact Flow.Linear.Query.read _
    | failed => rfl

theorem failed_async {h why} (bad : method h .asyncIterator = some (.failed why))
    (fallback : Bool) : eval (discover h fallback) = some why :=
  (discover_eq h fallback).trans (first_failure bad _)

theorem failed_sync {h why} (absent : method h .asyncIterator = some .absent)
    (bad : method h .iterator = some (.failed why)) (fallback : Bool) :
    eval (discover h fallback) = some why :=
  (discover_eq h fallback).trans (sync_failure absent bad _)

def locate : Subject → Flow.Linear.Query.Op Origin
  | .invalidMapper f => fetch (validate (realm (Arrays.build (some arrayProto) 0 [])) f.value) .done
  | .nullish missing => fetch (noInput (if missing then .undef else .primitive .null)) .done
  | .getter site => discover (realm (plain.put site.property getter)) false
  | .badMethod site v => discover (realm (plain.put site.property (.fresh v.value))) false
  | .bigint n =>
    let o := plain.put lengthKey (.fresh (.primitive (.big n)))
    discover (realm (o.put (indexKey 0) (.fresh (ArrayFrom.index 0)))) false
  | .large n =>
    discover (realm (plain.put lengthKey (.fresh (ArrayFrom.index n)))) true
  | .element =>
    let o := plain.put lengthKey (.fresh (ArrayFrom.index 1))
    discover (realm (o.put (indexKey 0) getter)) false
  | .generator isAsync => discover (generatorRealm isAsync) false

theorem locate_eq (x : Subject) : eval (locate x) = x.locate := by
  cases x with
  | invalidMapper | nullish => exact Flow.Linear.Query.read _
  | _ => exact discover_eq _ _

end JsProof.Test262.AsyncIteratorRejectComposition
