import Test262ArraySortAbortCapture

/-!
Successful callback failure allocates a fresh Test262Error. The
throw on the getter path occurs strictly before any comparator
request. The second invocation starts from the first, retained heap,
using a fresh literal and an explicit counter reset.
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
open ArrayPrepare (freshError exception)
open ArrayCopy (testProto)

def cells (xs : List Nat) := literal (xs.map fun x => some (.number (.ofNat x)))

def sample (a b : Nat) := ArraySortHooks.initial.setNode source (cells [a,b])

def expectedError (h : Memory) (e : V) (t : Memory) :=
  ∃ i, e = .object i ∧ h.node i = none ∧ t.node i = some {prototype := some testProto} ∧
    freshError t e testProto = true ∧ ∀ j o, h.node j = some o → t.node j = some o

theorem raised (h : Memory) :
    expectedError h (exception testProto h).1 (exception testProto h).2 := by
  obtain ⟨i,value,free,done,kept⟩ := ArrayPrepare.exception_fresh testProto h
  exact ⟨i,value,free,done,(ArrayPrepare.identifies ..).mpr rfl,kept⟩

def Raises (calls : Calls State) (entry : Entry) (body : Body) (h t : Memory) :=
  ∃ u e, Reached calls entry body h u ∧ expectedError u e t

def raises (calls : Calls State) (entry : Entry) (body : Body) (h : Memory) : Option Memory := do
  let t ← run calls entry body h
  return (exception testProto t).2

theorem thrown {calls entry body h t} (ok : raises calls entry body h = some t) :
    Raises calls entry body h t := by
  obtain ⟨u,yes,done⟩ := unpack ok
  cases done
  exact ⟨u,_,reached yes,raised u⟩

def getter := ArrayCopy.numberId
def receiver : Object :=
  (plain.put lengthKey (.fresh (num 1))).put (indexKey 0) (.accessor (some getter) none true true)
def fresh := ArrayCopy.initial .sorted receiver plain plain
def trap := ArrayCopy.barrier source getter

def failed : Option Memory := do
  let (.throwValue e,t) ← scan trap borrowed fresh | none
  guard (freshError t e testProto && !t.extra.bad)
  return t

def Failed (t : Memory) :=
  ∃ e n, borrowed.Resolved fresh ∧
    ArraySort.Executes (operations trap) fresh borrowed.request (.throwValue e,t) n ∧
    freshError t e testProto = true ∧ t.extra.bad = false

theorem failed_ok {t} (ok : failed = some t) : Failed t := by
  obtain ⟨⟨out,u⟩,ran,rest⟩ := unpack ok
  cases out with
  | throwValue e =>
    obtain ⟨_,right,done⟩ := unpack rest
    cases done
    obtain ⟨n,exec⟩ := before_callback (scanned ran)
    obtain ⟨error,good⟩ := Bool.and_eq_true_iff.mp (guarded right)
    exact ⟨_,n,(scanned ran).1,exec,error,by simpa only [Bool.not_eq_true'] using good⟩
  | _ => cases rest

def Sequenced.check (p : Sequenced) : Option Memory := do
  let t ← failed
  guard (decide (p.initial = p.untouched))
  let (i,u) := t.allocate (cells p.items)
  let z ← raises ArrayCopy.inactive (copy i) .first u
  guard (Body.first.final.strictEqual (.ofNat p.expected))
  return z

def Sequenced.Both (p : Sequenced) (z : Memory) :=
  ∃ t i u, Failed t ∧ p.initial = p.untouched ∧
    t.allocate (cells p.items) = (i,u) ∧ t.node i = none ∧ u.node i = some (cells p.items) ∧
    Raises ArrayCopy.inactive (copy i) .first u z ∧ Body.first.final.strictEqual (.ofNat p.expected) = true

theorem Sequenced.both {p : Sequenced} {z} (ok : p.check = some z) : p.Both z := by
  obtain ⟨t,error,rest⟩ := unpack ok
  obtain ⟨_,eq,rest⟩ := unpack rest
  obtain ⟨u,second,rest⟩ := unpack rest
  obtain ⟨_,counter,done⟩ := unpack rest
  cases done
  exact ⟨t,_,_,failed_ok error,of_decide_eq_true (guarded eq),rfl,t.allocate_fresh (cells p.items),
    t.node_allocate (cells p.items),thrown second,guarded counter⟩

end JsProof.Test262.ArraySortAbort
