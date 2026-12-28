import Test262AsyncIteratorProxyTraps
import Test262AsyncIteratorCopy

/-!
Array.fromAsync calls the custom constructor after choosing a route.
Every successful element definition precedes the next pull. The
final Set precedes Get(then) on the returned proxy. The latter has
no get trap and the ordinary null-prototype target has no thenable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn unit)
open Assignments (ascii)

open AsyncIteratorCopy (World Ready Handler ClientState delivered success listen submit
  withHeap nextSync convert awaitValue start settled settlement)

def Trial.prepare (p : Trial) : Option (Context × Ready) := do
  let (v,s) ← p.input.evaluate
  let (r,t) ← AsyncIteratorCopy.route v (s.heap.setNode logId freshLog)
  let (c,u) ← build t (ArrayFrom.args r.size) p.banner
  return (c,⟨{s with heap:=u},r,c.proxy⟩)

theorem initialized {p : Trial} {c r} (ok : p.prepare = some (c,r)) :
    ∃ v s t, p.input.evaluate = some (v,s) ∧
      AsyncIteratorCopy.route v (s.heap.setNode logId freshLog) = some (r.route,t) ∧
      build t (ArrayFrom.args r.route.size) p.banner = some (c,r.heap) ∧
      r.target = c.proxy ∧ r.promises = s.promises := by
  obtain ⟨⟨v,s⟩,ev,ok⟩ := unpack ok
  obtain ⟨⟨q,t⟩,route,ok⟩ := unpack ok
  obtain ⟨⟨o,u⟩,made,ok⟩ := unpack ok
  cases ok
  exact ⟨v,s,t,ev,route,made,rfl,rfl⟩

def setLength (c : Context) (h : Memory) (k : Nat) :=
  Proxies.set (base c) IteratorCells.invoke h c.proxy lengthKey (ArrayFrom.index k) (.object c.proxy)

def thenRead (c : Context) (h : Memory) :=
  Proxies.get (base c) IteratorCells.invoke h c.proxy (key "then") (.object c.proxy)

theorem fallback {c : Context} {h t} (apart : c.target ≠ c.proxy)
    (absent : lookup c h c.handler .read = (.normal none,t)) :
    thenRead c h = Objects.get IteratorCells.invoke t c.target (key "then") (.object c.proxy)
      t.nodes.length := by
  rw [thenRead,Proxies.get,Proxies.forwarded (live c h) (ordinary h apart) absent]

def finish (c : Context) (s : World) (k : Nat) : Option World := do
  let (.normal true,h) ← setLength c s.extra.ready.heap k | none
  let (.normal (.primitive .undef),t) ← thenRead c h | none
  (withHeap s t).settle 0 delivered

theorem finalized {c s k z} (ok : finish c s k = some z) :
    ∃ h t, setLength c s.extra.ready.heap k = some (.normal true,h) ∧
      thenRead c h = some (.normal .undef,t) ∧ (withHeap s t).settle 0 delivered = some z := by
  obtain ⟨⟨out,h⟩,written,ok⟩ := unpack ok
  cases out with
  | normal b =>
    cases b with
    | false => cases ok
    | true =>
      obtain ⟨⟨status,t⟩,read,next⟩ := unpack ok
      cases status with
      | normal v =>
        cases v with
        | primitive v =>
          cases v <;> try contradiction
          exact ⟨h,t,written,read,next⟩
        | _ => cases next
      | _ => cases next
  | _ => cases ok

def pull (c : Context) (s : World) (k : Nat) : Option World := do
  let r := s.extra.ready
  match r.route with
  | .sync i fn =>
    guard (k < ArraySearch.limit)
    let (done,x,t) ← nextSync r.heap i fn r.promises
    submit (withHeap s t) k x done
  | .indexed i length =>
    if k < length then
      let value ← Indexed.read r.heap i (indexKey k)
      awaitValue s k (← convert r.promises value)
    else finish c s k

def indexWrite (c : Context) (h : Memory) (k : Nat) (d : Datum) :=
  Integrity.Proxy.define (hooks c) h c.proxy (indexKey k) (.full (.fresh (.primitive d)))

def write (c : Context) (s : World) (k : Nat) (d : Datum) : Option World := do
  let (.normal true,h) ← indexWrite c s.extra.ready.heap k d | none
  pull c (withHeap s h) (k+1)

theorem captured {s : World} {i n} (c : Context)
    (saved : s.extra.ready.route = .indexed i n) :
    pull c s n = finish c s n := by
  unfold pull;dsimp only;rw [saved];dsimp only;rw [ite_eq_right (Nat.lt_irrefl n)]

theorem ordered {c s k d u} (ok : write c s k d = some u) :
    ∃ t, indexWrite c s.extra.ready.heap k d = some (.normal true,t) ∧
      pull c (withHeap s t) (k+1) = some u := by
  obtain ⟨⟨out,t⟩,wrote,next⟩ := unpack ok
  cases out with
  | normal a =>
    cases a with
    | false => cases next
    | true => exact ⟨t,wrote,next⟩
  | _ => cases next
end JsProof.Test262.AsyncIteratorProxy
