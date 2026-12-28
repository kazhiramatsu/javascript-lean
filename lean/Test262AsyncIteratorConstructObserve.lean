import Test262AsyncIteratorConstructLoop

/-!
Only ordinary result reads, the actual constructor prototype and
the dense call-log projection are observed. Failed assertions stop
the checker. A splice from zero clears the local dense log only after
its last comparison, with no other reference to the removed array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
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
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

def same (a : Active) (property : Key) (n : Nat) : Option Unit :=
  guard (decide (Indexed.read a.heap a.target property = some (ArrayFrom.index n)))

def readList (a : Active) (k : Nat) : List Nat → Option Unit
  | [] => some ()
  | n::ns => do
    same a (indexKey k) n
    readList a (k+1) ns

def Claim.observe (a : Active) : Claim → Option Unit
  | .isArray => guard (a.heap.extra.destinations.contains a.target)
  | .belongs => do
    let .object proto ← Indexed.read a.heap ctor (key "prototype") | none
    guard (← Lineage.contains a.heap a.target proto)
  | .actual xs => do
    same a lengthKey xs.length
    readList a 0 xs
  | .length n => same a lengthKey n
  | .item i n => same a (indexKey i) n
  | .calls n => guard (a.calls.length = n)
  | .arguments i xs => guard (decide ((a.calls.drop i).head? = some (xs.map ArrayFrom.index)))
  | .returned b => guard (a.returned = b)

def observe (a : Active) : List Claim → Option Unit
  | [] => some ()
  | c::cs => do
    c.observe a
    observe a cs

def approved (s : World) (trial : Trial) : World :=
  changeState s {s.extra.state with
    checked:=s.extra.state.checked+1
    calls:=if trial.reset then [] else s.extra.state.calls}

def inspect (s : World) (src : Nat) (out : Async.Outcome) (x : Trial) : Option World := do
  guard (decide (out = delivered src))
  let a ← s.extra.state.current
  guard (a.exhausted && !x.claims.isEmpty)
  observe a x.claims
  return approved s x

theorem observed {a cs} (ok : observe a cs = some ()) {c} (present : c ∈ cs) :
    c.observe a = some () := by
  induction present with
  | head =>
    obtain ⟨u,first,_⟩ := unpack ok
    cases u;exact first
  | tail _ _ ih =>
    obtain ⟨_,_,rest⟩ := unpack ok
    exact ih rest

theorem actual_get {a p n} (ok : same a p n = some ()) (call : Calls State) :
    Get call a.heap a.target p (.object a.target) a.heap.nodes.length
      (.normal (ArrayFrom.index n),a.heap) :=
  Indexed.get_data (of_decide_eq_true (guarded ok)) call

theorem belongs {a} (ok : Claim.belongs.observe a = some ()) :
    ∃ proto, Indexed.read a.heap ctor (key "prototype") = some (.object proto) ∧
      Reach a.heap a.target proto := by
  obtain ⟨v,read,ok⟩ := unpack ok
  cases v with
  | object i =>
    obtain ⟨b,hit,ok⟩ := unpack ok
    exact ⟨i,read,(Lineage.contains_iff hit).mp (guarded ok)⟩
  | _ => cases ok

theorem all_claims {s t src out x} (ok : inspect s src out x = some t) :
    out = delivered src ∧ t.extra.state.checked = s.extra.state.checked+1 ∧
    t.extra.state.calls = (if x.reset then [] else s.extra.state.calls) ∧
    ∃ a, s.extra.state.current = some a ∧ a.exhausted = true ∧
      ∀ c, c ∈ x.claims → c.observe a = some () := by
  obtain ⟨_,passed,ok⟩ := unpack ok
  obtain ⟨a,saved,ok⟩ := unpack ok
  obtain ⟨_,done,ok⟩ := unpack ok
  obtain ⟨u,effects,ok⟩ := unpack ok
  cases u;cases ok
  exact ⟨of_decide_eq_true (guarded passed),rfl,rfl,a,saved,
    (Bool.and_eq_true_iff.mp (guarded done)).1,fun _ found => observed effects found⟩
end JsProof.Test262.AsyncIteratorConstruct
