import Test262ArrayBrandsCall

/-!
A trace is accepted only when the inherited call resolves, the
current length is a safe integer and the assertion succeeds. Its
bound concerns every visited index, even an absent property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBrands
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (stringProto objectCtor)
open ArrayInherited (lookup)
open ArrayCallback (Event Executes)

def Goal.check (h : Memory) (v : V) : Goal → Bool
  | .result b => Properties.same v (flag b)
  | .length n =>
    match v with
    | .object i => checkedField h i lengthKey (num n)
    | _ => false
  | .item k d =>
    match v with
    | .object i => checkedField h i (indexKey k) (.primitive d)
    | _ => false

def observe (g : Goal) (tr : Trail State) :=
  match tr.result with
  | .normal v => !tr.heap.extra.bad && g.check tr.heap v
  | _ => false

def checkStart (p : Program) (h : Memory) :=
  ArrayInherited.lookup p.method false source h && decide (p.receiver.length ≤ ArraySearch.limit) &&
    checkedField h source lengthKey (num p.receiver.length)

def drive (p : Program) (i : ObjectId) (b : Probe) (h : Memory) : Option (Trail State) := do
  guard (checkStart p h)
  let tr ← ArrayCallback.run (ops b.body i) h (request p.method i) p.receiver.length
  guard (observe b.goal tr)
  return tr

def Checked (p : Program) (i : ObjectId) (b : Probe) (h : Memory) (tr : Trail State) :=
  checkStart p h = true ∧ Executes (ops b.body i) h (request p.method i) tr ∧
    tr.events.length ≤ p.receiver.length ∧ observe b.goal tr = true ∧
    ∀ e ∈ tr.events, e.index < p.receiver.length

variable {p : Program} {i : ObjectId} {b : Probe} {h : Memory} {tr : Trail State}
  {e : Event} {n k : Nat} {s v : Text}

theorem trace_bound (ok : checkStart p h = true)
    (run : Executes (ops b.body i) h (request p.method i) tr)
    (seen : e ∈ tr.events) : e.index < p.receiver.length := by
  obtain ⟨left,len⟩ := Bool.and_eq_true_iff.mp ok
  have safe := of_decide_eq_true (Bool.and_eq_true_iff.mp left).2
  have read : (ops b.body i).base.get h source lengthKey =
      some (.normal (num p.receiver.length),h) := get_iff.mp (checked_get len)
  exact run.after_numeric_length rfl read rfl safe seen

theorem drive_iff : drive p i b h = some tr ↔ Checked p i b h tr := by
  constructor
  · intro ok
    obtain ⟨_,start,rest⟩ := unpack ok
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    obtain ⟨exec,bound⟩ := ArrayCallback.run_iff.mp ran
    exact ⟨guarded start,exec,bound,guarded seen,
      fun _ mem => trace_bound (b:=b) (guarded start) exec mem⟩
  · rintro ⟨start,run,bound,seen,_⟩
    rw [drive,start,ArrayCallback.run_iff.mpr ⟨run,bound⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [seen];rfl

theorem no_inherited_index (start : setup p.method p.receiver = some h)
    (form : p.receiver = .boxed s k v) {prior : Memory}
    (ok : Checked p i b prior tr) (seen : e ∈ tr.events) : e.index < k := by
  rw [form] at start
  have small := ok.2.2.2.2 e seen
  rw [form] at small
  exact Nat.lt_of_lt_of_le small (installed_box start).1

theorem reads_before_visiting (ok : Checked p i b h tr) :
    Get IteratorCells.invoke h source lengthKey (.object source) h.nodes.length
      (.normal (num p.receiver.length),h) ∧
    Get IteratorCells.invoke h arrayProto (key (methodName p.method)) (.object arrayProto)
      h.nodes.length (.normal (.object methodId),h) := by
  obtain ⟨left,len⟩ := Bool.and_eq_true_iff.mp ok.1
  have base := (Bool.and_eq_true_iff.mp left).1
  dsimp only [ArrayInherited.lookup,Bool.false_eq_true,ite_false] at base
  exact ⟨checked_get len,ArrayPrepare.installed_get
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp base).1).2⟩
end JsProof.Test262.ArrayBrands
