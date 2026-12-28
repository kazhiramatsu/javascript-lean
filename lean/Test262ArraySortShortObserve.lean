import Test262ArraySortShortRealm

/-!
Read the actual Script counters in each final store. Relative to the
draft assertions the earlier edition has two additional index accesses,
so its first assertion succeeds and its second must fail. A label is
observed separately from the numeric SameValue test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortShort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)
open IteratorMutate (increment increased)
open ArrayBorrow (requireOK)

def Reads (t : Memory) (i : ObjectId) (k : Key) (v : V) :=
  Get IteratorCells.invoke t i k (.object i) t.nodes.length (.normal v,t)

def Program.checked (p : Program) (t : Memory) (events : List ObjectId) (n : Nat) :=
  decide (t.extra.bad = false ∧ t.extra.destinations = events) &&
  checkedField t global (key lengthsName) (num p.lengths.count) &&
  checkedField t global (key accessName) (num n)

def Program.Observed (p : Program) (t : Memory) (events : List ObjectId) (n : Nat) :=
  t.extra.bad = false ∧ t.extra.destinations = events ∧
    Reads t global (key lengthsName) (num p.lengths.count) ∧
    Reads t global (key accessName) (num n)

def Program.borrowed (p : Program) :=
  ArrayEdge.resolved p.initial "sort" methodId &&
  checkedField p.initial global (key "obj") (.object source)

def Program.Borrowed (p : Program) :=
  Reads p.initial arrayCtor (key "prototype") (.object arrayProto) ∧
  Reads p.initial arrayProto (key "sort") (.object methodId) ∧
  Reads p.initial methodId (key "call") (.object callId) ∧
  Reads p.initial global (key "obj") (.object source)

theorem borrowed {p : Program} (ok : p.borrowed = true) : p.Borrowed := by
  obtain ⟨valid,obj⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sort,call⟩ := ArrayEdge.resolved_call valid
  exact ⟨checked_get (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1,
    sort,call,checked_get obj⟩

theorem observed {p : Program} {t events n} (ok : p.checked t events n = true) :
    p.Observed t events n := by
  obtain ⟨ok,a⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,l⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bad,log⟩ := of_decide_eq_true ok
  exact ⟨bad,log,checked_get l,checked_get a⟩

def shortLog := [sizeId]
def fixedLog := [sizeId,readId,writeId]
def Program.fixedCount (p : Program) := p.access.count + 2

def Program.run (p : Program) : Option (Memory × Memory) := do
  guard p.borrowed
  let (.normal plan,t) ← ArraySort.prepare p.ops p.initial request | none
  guard (decide (plan.method = .sort ∧ plan.source = source ∧ plan.length = 1))
  guard (p.checked t shortLog p.access.count)
  let (.normal v,u) ← ArraySort.Draft.resume p.ops 1 plan t | none
  guard (decide (v = .object source ∧ num p.fixedCount ≠ num p.access.count))
  guard (p.checked u fixedLog p.fixedCount)
  return (t,u)

def Program.Diagnostic (p : Program) (t u : Memory) :=
  p.Borrowed ∧
  ArraySort.Draft.Executes p.ops p.initial request (.normal (.object source),t) 0 ∧
  p.Observed t shortLog p.access.count ∧
  ArraySort.Executes p.ops p.initial request (.normal (.object source),u) 1 ∧
  p.Observed u fixedLog p.fixedCount ∧ num p.fixedCount ≠ num p.access.count

variable {p : Program} {t u : Memory} {plan : ArraySort.Plan}

theorem resumed
    (ready : ArraySort.prepare p.ops p.initial request = some (.normal plan,t))
    (size : plan.length = 1)
    (run : ArraySort.Draft.resume p.ops 1 plan t = some (.normal (.object source),u)) :
    ArraySort.Executes p.ops p.initial request (.normal (.object source),u) 1 := by
  have done : ArraySort.invoke p.ops p.initial request 1 = some (.normal (.object source),u) := by
    rw [ArraySort.invoke,ready]
    exact run
  obtain ⟨n,ran,_⟩ := ArraySort.invoke_iff.mp done
  obtain ⟨_,_,_,_,_,start,_,_,_,_,_,cost,_⟩ := ArraySort.normal_result ran
  rw [ready] at start
  cases start
  rw [cost,size] at ran
  exact ran

theorem diagnostic (ok : p.run = some (t,u)) : p.Diagnostic t u := by
  obtain ⟨_,call,ok⟩ := unpack ok
  obtain ⟨⟨a,_⟩,start,ok⟩ := unpack ok
  cases a with
  | normal plan =>
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨mode,site,len⟩ := of_decide_eq_true (guarded valid)
    obtain ⟨_,early,ok⟩ := unpack ok
    obtain ⟨⟨r,_⟩,run,ok⟩ := unpack ok
    cases r with
    | normal v =>
      obtain ⟨_,proof,last⟩ := unpack ok
      obtain ⟨_,late,finish⟩ := unpack last
      cases finish
      obtain ⟨rfl,ne⟩ := of_decide_eq_true (guarded proof)
      have stop := ArraySort.Draft.Executes.short start mode (Nat.le_of_eq len)
      rw [site] at stop
      exact ⟨borrowed (guarded call),stop,observed (guarded early),resumed start len run,
        observed (guarded late),ne⟩
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArraySortShort
