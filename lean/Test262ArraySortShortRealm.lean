import Test262ArraySortShortRead

/-!
Three distinct callback identities are recorded in execution order in the
heap's trace field. Only the length getter, indexed getter and indexed setter
are callable here. Their argument lists are checked, including the original
singleton value at Set. Counter updates use the ordinary Script global data
properties, number addition and Set.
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

def sizeId := control
def readId := expected
def writeId := repeated

def receiver : Object :=
  let o := plain.put lengthKey (.accessor (some sizeId) none true true)
  o.put (indexKey 0) (.accessor (some readId) (some writeId) true true)

def Program.bindings (p : Program) :=
  let g := variableSlot plain (key lengthsName) (num p.startLengths)
  let g := variableSlot g (key accessName) (num p.startAccess)
  variableSlot g (key "obj") (.object source)

def Program.initial (p : Program) : Memory :=
  let h := ArrayBorrow.sorting.setNode source receiver
  let h := (h.setNode sizeId ArrayAt.fn).setNode readId ArrayAt.fn
  (h.setNode writeId ArrayAt.fn).setNode global p.bindings

def request : ArraySort.Request := ⟨.sort,.object source,.undef⟩

def Program.shape (p : Program) (f : ObjectId) (self : V) (args : List V) :=
  decide (self = .object source ∧
    ((f = sizeId ∨ f = readId) ∧ args = [] ∨ f = writeId ∧ args = [num p.item]))

def counter (f : ObjectId) := if f = sizeId then key lengthsName else key accessName

def Program.result (p : Program) (f : ObjectId) : V :=
  if f = sizeId then num 1 else if f = readId then num p.item else .undef

def mark (h : Memory) (f : ObjectId) : Memory :=
  {h with extra:={h.extra with destinations:=h.extra.destinations ++ [f]}}

def Program.calls (p : Program) : Calls State := fun f self args h =>
  if p.shape f self args then
    match increment h global (counter f) with
    | some (_,t) => (.normal (p.result f),mark t f)
    | none => ArrayCopy.unknown h
  else ArrayCopy.unknown h

def Program.put (p : Program) (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  (Objects.set p.calls h i k v (.object i) h.nodes.length).map requireOK

def Program.ops (p : Program) : ArraySort.Ops State :=
  let a := ArrayCopy.range .plain p.calls
  ArrayCopy.sorting {a with edit := {a.edit with put := p.put,erase := ArrayBorrow.erase}}

variable {p : Program} {h t : Memory} {f i : ObjectId} {v self : V} {args : List V}
  {k : Key} {out : Outcome State Unit}

theorem invocation (ok : p.calls f self args h = (.normal v,t)) :
    self = .object source ∧
    ((f = sizeId ∨ f = readId) ∧ args = [] ∨ f = writeId ∧ args = [num p.item]) ∧
    v = p.result f ∧ ∃ old new u,
      Indexed.read h global (counter f) = some (.primitive (.number old)) ∧
      Compound.ArithmeticNumber.sum old (.ofNat 1) = some new ∧
      Set IteratorCells.invoke h global (counter f) (.primitive (.number new))
        (.object global) h.nodes.length (.normal true,u) ∧ t = mark u f := by
  unfold Program.calls at ok
  cases valid : p.shape f self args with
  | false => rw [valid] at ok; cases ok
  | true =>
    rw [valid,ite_eq_left rfl] at ok
    obtain ⟨a,b⟩ := of_decide_eq_true valid
    cases inc : increment h global (counter f) with
    | none => rw [inc] at ok; cases ok
    | some pair =>
      obtain ⟨n,u⟩ := pair
      rw [inc] at ok
      cases ok
      obtain ⟨old,new,read,plus,_,set⟩ := increased inc
      exact ⟨a,b,rfl,old,new,u,read,plus,set,rfl⟩

theorem written (ok : p.put h i k v = some out) :
    ∃ raw, Set p.calls h i k v (.object i) h.nodes.length raw ∧ requireOK raw = out := by
  obtain ⟨r,step,result⟩ := Assign.map_some ok
  exact ⟨r,set_iff.mpr step,result⟩
end JsProof.Test262.ArraySortShort
