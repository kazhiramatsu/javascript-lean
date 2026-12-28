import Test262ArrayConcatAccessRead

/-!
Reserve separate hidden identities for both receivers, the ordinary
argument, descriptor objects and accessor functions. Reassigning calls
allocates a fresh log. Getter bodies resolve its global binding on entry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatAccess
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open ArrayConcatItems (arguments)

def ctorGetter := 31
def symbolGetter := 32
def ctorDescriptor := 33
def symbolDescriptor := 34
def firstLog := 35
def callsKey := key "calls"
def ctorKey := ArraySpecies.ctorKey
def speciesKey := IteratorCells.speciesKey

def Site.arrayId : Site → Nat
  | .receiver .. => source
  | .argument => expected

def Site.flagId : Site → Nat
  | .receiver .. => source
  | .argument => control

def Site.arg : Site → V
  | .receiver v _ => .primitive v
  | .argument => .object control

def Site.answer : Site → V
  | .receiver _ v => .primitive v
  | .argument => .object control

def Site.between (before after : Memory) : Site → Memory
  | .receiver .. => after
  | .argument => before

def descriptor (f : Nat) :=
  (plain.put (key "get") (.fresh (.object f))).put (key "configurable") (.fresh (flag true))

def initial : Memory :=
  let g := plain.put callsKey (.data (.object firstLog) true true false)
  let h := ArrayConcatItems.initial (literal []) plain g
  let a := ArrayConcatItems.arrayMethods.put (key "push") (.data (.object pushId) true false true)
  let h := (h.setNode arrayProto a).setNode expected (literal [])
  {h with nodes:=h.nodes ++ [ArrayAt.fn,ArrayAt.fn,descriptor ctorGetter,descriptor symbolGetter,literal []]}

def nextLog (h : Memory) :=
  let (j,t) := h.allocate (literal [])
  setValue t global callsKey (.object j)

def NextLog (h t : Memory) :=
  let (j,u) := h.allocate (literal [])
  h.node j = none ∧ u.node j = some (literal []) ∧
    Set IteratorCells.invoke u global callsKey (.object j) (.object global) u.nodes.length (.normal true,t)

theorem reset {h t} (ok : nextLog h = some t) : NextLog h t :=
  ⟨h.allocate_fresh (literal []),h.node_allocate _,assigned ok⟩

theorem available :
    Reads initial global callsKey (.object firstLog) ∧ initial.node firstLog = some (literal []) ∧
    initial.node source = some (literal []) ∧ initial.node expected = some (literal []) ∧
    initial.node control = some plain ∧ initial.node ctorDescriptor = some (descriptor ctorGetter) ∧
    initial.node symbolDescriptor = some (descriptor symbolGetter) :=
  ⟨checked_get rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def brand (h : Memory) (i : Nat) : Option (Outcome State Bool) :=
  if i = source || i = expected then some (.normal true,h)
  else if i = control then some (.normal false,h) else none

theorem array (s : Site) (h : Memory) : brand h s.arrayId = some (.normal true,h) := by
  cases s <;> rfl
end JsProof.Test262.ArrayConcatAccess
