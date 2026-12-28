import Test262ArrayCutOverflow

/-!
Closure effects are updates of separate writable bindings. The getter
runs before ToLength. The setter receives the final numeric argument
and records it after incrementing its own counter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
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

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

def getsKey := key Read.getCount
def setsKey := key Read.setCount
def capture := key Read.capture
def spliceKey := key "splice"

def getterOnly := (plain.put lengthKey (.accessor (some getterId) none true true))
  |>.put spliceKey (.fresh (.object spliceId))

def first (fn : ObjectId) (self : V) (args : List V) (h : Memory) : Reply :=
  if fn = getterId ∧ self = .object source ∧ args = [] then
    (.normal (num 0),h)
  else ArrayCopy.unknown h

def Trace.start (c : Trace) : Memory :=
  let obj := plain.put lengthKey (.accessor (some getterId) (some setterId) true true)
  let vars := variableSlot plain getsKey (num c.gets)
  let vars := variableSlot vars setsKey (num c.sets)
  initial obj (variableSlot vars capture .undef)

def store (h : Memory) (v : V) : Option Memory := do
  let (_,t) ← increment h global setsKey
  setValue t global capture v

def Trace.body (c : Trace) (h : Memory) (fn : ObjectId) (args : List V) : Option Reply := do
  if fn = getterId ∧ args = [] then
    let (_,t) ← increment h global getsKey
    return (.normal (.primitive c.size),t)
  guard (decide (fn = setterId))
  let [v] := args | none
  return (.normal .undef,← store h v)

def Trace.calls (c : Trace) : Calls State := fun fn self args h =>
  if self = .object source then (c.body h fn args).getD (ArrayCopy.unknown h)
  else ArrayCopy.unknown h

def Increased (h t : Memory) (k : Key) :=
  ∃ x y, Get IteratorCells.invoke h global k (.object global) h.nodes.length
      (.normal (.primitive (.number x)),h) ∧
    Compound.ArithmeticNumber.sum x (.ofNat 1) = some y ∧
    Set IteratorCells.invoke h global k (.primitive (.number y)) (.object global)
      h.nodes.length (.normal true,t)

def Stored (h t : Memory) (v : V) :=
  ∃ u, Increased h u setsKey ∧ AssignsGlobal u v t
where
  AssignsGlobal (u : Memory) (v : V) (t : Memory) :=
    Set IteratorCells.invoke u global capture v (.object global) u.nodes.length (.normal true,t)

variable {h t : Memory} {v : V} {c : Trace} {n : Nat} {k : Key}

theorem increased_by_one (ok : increment h global k = some (n,t)) : Increased h t k := by
  obtain ⟨x,y,found,added,_,put⟩ := increased ok
  exact ⟨x,y,Indexed.get_data found _,added,put⟩

theorem stored (ok : store h v = some t) : Stored h t v := by
  obtain ⟨⟨_,_⟩,count,write⟩ := unpack ok
  exact ⟨_,increased_by_one count,assigned write⟩

theorem getter {a} (ok : c.calls getterId (.object source) [] h = (.normal a,t)) :
    a = .primitive c.size ∧ Increased h t getsKey := by
  rw [Trace.calls,ite_eq_left rfl] at ok
  change ((increment h global getsKey).bind fun pair => some
    (Completion.normal (Objects.Value.primitive c.size),pair.2)).getD
      (ArrayCopy.unknown h) = _ at ok
  cases step : increment h global getsKey with
  | none => rw [step] at ok;cases ok
  | some pair =>
    obtain ⟨_,_⟩ := pair
    rw [step] at ok
    cases ok
    exact ⟨rfl,increased_by_one step⟩

theorem setter {a} (ok : c.calls setterId (.object source) [v] h = (.normal a,t)) :
    a = .undef ∧ Stored h t v := by
  rw [Trace.calls,ite_eq_left rfl] at ok
  change ((store h v).bind fun u => some (Completion.normal Objects.Value.undef,u)).getD
    (ArrayCopy.unknown h) = _ at ok
  cases step : store h v with
  | none => rw [step] at ok;cases ok
  | some => rw [step] at ok;cases ok;exact ⟨rfl,stored step⟩
end JsProof.Test262.ArrayCut
