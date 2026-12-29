import Test262ArraySortAbortHistory

/-!
The comparator must already be callable. Its placeholder sorting
key is never used because each supported path stops before ordering
or writing. The ordinary ArraySort protocol handles both allocation
and indexed reads, including the skip-holes versus read-through split.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortAbort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get methodId)
open ArrayPrepare (callId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed Large active trace)
open TypedArrays.Order (Query)
open ArraySortHooks (Reads)
open ArraySort (Request Plan)

structure Entry where
  method : ArraySort.Method
  receiver : Nat
  borrowed : Bool := false

def Entry.name (e : Entry) : String :=
  match e.method with
  | .sort => "sort"
  | .toSorted => "toSorted"

def Entry.base (e : Entry) := if e.borrowed then arrayProto else e.receiver

def Entry.loaded (e : Entry) (h : Memory) :=
  checkedField h e.base (key e.name) (.object methodId) &&
  (!e.borrowed || checkedField h methodId (key "call") (.object callId))

def Entry.Resolved (e : Entry) (h : Memory) :=
  Reads h e.base (key e.name) (.object methodId) ∧
  (e.borrowed = true → Reads h methodId (key "call") (.object callId))

theorem Entry.resolved {e : Entry} {h} (ok : e.loaded h = true) : e.Resolved h := by
  rw [loaded,Bool.and_eq_true] at ok
  refine ⟨checked_get ok.1,?_⟩
  intro borrow
  have yes := ok.2
  rw [borrow] at yes
  exact checked_get yes

def Entry.request (e : Entry) : Request := ⟨e.method,.object e.receiver,.object mapFn⟩
def sort : Entry := ⟨.sort,source,false⟩
def borrowed : Entry := ⟨.toSorted,source,true⟩
def copy (i : ObjectId) : Entry := ⟨.toSorted,i,false⟩

def operations (calls : Calls State) : ArraySort.Ops State :=
  { range := ArrayCopy.range .plain calls
    comparison := fun _ v => if v = .object mapFn then some (some (fun _ => none)) else none }

def scan (calls : Calls State) (entry : Entry) (h : Memory) :
    Option (Outcome State (List V)) := do
  guard (entry.loaded h)
  let (.normal p,t) ← ArraySort.prepare (operations calls) h entry.request | none
  ArraySort.scan (operations calls) p t 0 [] 40

def Captured (calls : Calls State) (entry : Entry) (h : Memory) (out : Outcome State (List V)) :=
  entry.Resolved h ∧ ∃ p t n,
    ArraySort.prepare (operations calls) h entry.request = some (.normal p,t) ∧
    ArraySort.Visits (operations calls) p t 0 [] out n

theorem scanned {calls entry h out} (ok : scan calls entry h = some out) :
    Captured calls entry h out := by
  obtain ⟨_,load,rest⟩ := unpack ok
  obtain ⟨⟨r,t⟩,prep,done⟩ := unpack rest
  cases r with
  | normal p =>
    obtain ⟨n,visits,_⟩ := ArraySort.scan_iff.mp done
    exact ⟨Entry.resolved (guarded load),p,t,n,prep,visits⟩
  | _ => cases done

theorem before_callback {calls entry h v t}
    (ok : Captured calls entry h (.throwValue v,t)) :
    ∃ n, ArraySort.Executes (operations calls) h entry.request (.throwValue v,t) n := by
  obtain ⟨_,_,_,n,prep,done⟩ := ok
  exact ⟨n,.readThrown prep done⟩

def run (calls : Calls State) (entry : Entry) (b : Body) (h : Memory) : Option Memory := do
  let (.normal xs,t) ← scan calls entry h | none
  guard (!t.extra.bad && b.ready xs)
  return t

def Reached (calls : Calls State) (entry : Entry) (b : Body) (h t : Memory) :=
  ∃ xs, Captured calls entry h (.normal xs,t) ∧ t.extra.bad = false ∧ b.Scheduled xs

theorem reached {calls entry b h t} (ok : run calls entry b h = some t) :
    Reached calls entry b h t := by
  obtain ⟨⟨r,u⟩,seen,rest⟩ := unpack ok
  cases r with
  | normal xs =>
    obtain ⟨_,guardedReady,done⟩ := unpack rest
    cases done
    obtain ⟨clean,ready⟩ := Bool.and_eq_true_iff.mp (guarded guardedReady)
    exact ⟨xs,scanned seen,by simpa only [Bool.not_eq_true'] using clean,scheduled ready⟩
  | _ => cases rest

end JsProof.Test262.ArraySortAbort
