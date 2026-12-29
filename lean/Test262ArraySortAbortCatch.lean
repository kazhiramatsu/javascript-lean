import Test262ArraySortAbortGetter

/-!
Error construction puts the message on a fresh object. The catch
reads that property and pushes the value. The sparse input is still
observed before any sorted-list writes, including through in and
hasOwnProperty. A Test262Error thrown during comparison instead goes
to the assertion helper before any comparison of the journal.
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
open Iteration

def matchesLog (p : Observers) (h : Memory) : Bool :=
  let (i,t) := h.allocate (cells p.expected)
  Test262.ArrayFlat.compare t (.object control) (.object i)

def Observers.check (p : Observers) : Option Memory := do
  let h ← raises p.calls borrowed .direct origin
  guard (matchesLog p h)
  return h

def Observers.Passed (p : Observers) (h : Memory) :=
  Raises p.calls borrowed .direct origin h ∧
  ∃ i t, h.allocate (cells p.expected) = (i,t) ∧
    Test262.ArrayFlat.EqualElements t (.object control) (.object i)

theorem Observers.observed {p : Observers} {h} (ok : p.check = some h) : p.Passed h := by
  obtain ⟨u,ran,rest⟩ := unpack ok
  obtain ⟨_,yes,done⟩ := unpack rest
  cases done
  exact ⟨thrown ran,_,_,rfl,Test262.ArrayFlat.compared (guarded yes)⟩

def exceptionObject (message : Text) :=
  Object.put {prototype:=some IteratorCells.Id.errorProto} (key "message")
    (.data (.primitive (.text message)) true false true)

def caught (message : Text) (h : Memory) : Option Memory := do
  let (e,t) := h.allocate (exceptionObject message)
  let .primitive (.text m) ← Indexed.read t e (key "message") | none
  ArraySortHooks.log t m

def Caught (message : Text) (h u : Memory) :=
  ∃ e t, h.allocate (exceptionObject message) = (e,t) ∧ h.node e = none ∧
    Reads t e (key "message") (.primitive (.text message)) ∧ ArraySortHooks.Logged t message u

theorem caught_ok {message h u} (ok : caught message h = some u) : Caught message h u := by
  let e := h.nodes.length
  let t := (h.allocate (exceptionObject message)).2
  have got : Reads t e (key "message") (.primitive (.text message)) := by
    have node : t.node e = some (exceptionObject message) := h.node_allocate _
    have enough : 1 ≤ t.nodes.length :=
      Nat.lt_of_le_of_lt (Nat.zero_le e) (Heap.node_lt node)
    exact ⟨_,(Search.own (n:=0) node (Object.own_put ..)).mono enough,.data⟩
  obtain ⟨v,read,rest⟩ := unpack ok
  have eq := Get.deterministic (Indexed.get_data read IteratorCells.invoke) got
  cases eq
  exact ⟨e,t,rfl,h.allocate_fresh (exceptionObject message),got,ArraySortHooks.logged rest⟩

def inherited (p : ArraySortHooks.Program) (message : Text) : Option Memory := do
  let h ← p.start
  let t ← run p.calls sort .third h
  let u ← caught message t
  guard (p.assertions.all (ArraySortHooks.Observation.check u))
  return u

def Inherited (p : ArraySortHooks.Program) (message : Text) (u : Memory) :=
  ∃ h t, p.Start h ∧ Reached p.calls sort .third h t ∧ Caught message t u ∧
    ∀ q ∈ p.assertions, q.Holds u

theorem inherited_ok {p message u} (ok : inherited p message = some u) :
    Inherited p message u := by
  obtain ⟨h,beginning,rest⟩ := unpack ok
  obtain ⟨t,seen,rest⟩ := unpack rest
  obtain ⟨v,logged,rest⟩ := unpack rest
  obtain ⟨_,yes,done⟩ := unpack rest
  cases done
  exact ⟨h,t,ArraySortHooks.started beginning,reached seen,caught_ok logged,
    ArraySortHooks.all_checks (guarded yes)⟩

end JsProof.Test262.ArraySortAbort
