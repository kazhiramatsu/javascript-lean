import Test262ArrayConcatProxyRealm

/-!
Fresh ordinary objects and proxy records share an identity space. Global
var declarations have unique own bindings. The grammar has no operation
that writes an identifier after declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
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
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)


structure Registry where
  arrays : List Nat := []
  plainIds : List Nat := []
  proxies : List Entry := []

def lookup (h : Memory) (x : String) : Option Nat := do
  let some (.data (.object i) ..) := (← h.node global).own (key x) | none
  guard (checkedField h global (key x) (.object i))
  return i

theorem global_read {h x i} (ok : lookup h x = some i) :
    Reads h global (key x) (.object i) := by
  obtain ⟨o,_,ok⟩ := unpack ok
  cases e : o.own (key x) with
  | none => rw [e] at ok;cases ok
  | some d =>
    rw [e] at ok
    cases d with
    | accessor => cases ok
    | data v =>
      cases v with
      | primitive | symbol => cases ok
      | object j =>
        obtain ⟨_,valid,ok⟩ := unpack ok
        cases ok
        exact checked_get (guarded valid)

def bind (h : Memory) (x : String) (i : Nat) : Option Memory := do
  let o ← h.node global
  guard (o.own (key x)).isNone
  let t := h.setNode global (o.put (key x) (.data (.object i) true true false))
  guard (decide (lookup t x = some i))
  return t

theorem entry_created {h x i t} (ok : bind h x i = some t) :
    (∃ o, h.node global = some o ∧ o.own (key x) = none) ∧
    Reads t global (key x) (.object i) := by
  obtain ⟨o,seen,ok⟩ := unpack ok
  obtain ⟨_,fresh,ok⟩ := unpack ok
  obtain ⟨_,bound,ok⟩ := unpack ok
  cases ok
  refine ⟨⟨o,seen,?_⟩,global_read (of_decide_eq_true (guarded bound))⟩
  have test := guarded fresh
  cases e : o.own (key x) with
  | none => rfl
  | some => rw [e] at test;cases test

def Registry.entry (a : Registry) (i : Nat) :=
  a.proxies.find? (fun p => decide (p.proxy = i))

def Registry.handle (a : Registry) (i : Nat) :=
  a.proxies.find? (fun p => decide (p.pair.map Prod.fst = some i))

def Registry.link (a : Registry) (h : Memory) (i : Nat) : Link :=
  match a.entry i with
  | none => .ordinary
  | some p => if p.live h then .live p.target p.handler else .revoked

def Registry.brand (a : Registry) (h : Memory) (i : Nat) : Option (Outcome State Bool) :=
  if i = source || i = arrayProto || a.arrays.contains i then some (.normal true,h)
  else if a.plainIds.contains i then some (.normal false,h)
  else none

def Registry.newArray (a : Registry) (h : Memory) : Registry × Nat × Memory :=
  let (i,t) := h.allocate (literal [])
  ({a with arrays:=i::a.arrays},i,t)

def Registry.newProxy (a : Registry) (h : Memory) (i : Nat) (revocable : Bool) (trap : Trap) :
    Registry × Nat × Memory :=
  let (f,h) := if trap = .none then (0,h) else h.allocate ArrayAt.fn
  let handler := if trap = .none then plain else plain.put getKey (.fresh (.object f))
  let (j,h) := h.allocate handler
  let (p,h) := h.allocate (cell i j)
  if revocable then
    let (g,h) := h.allocate ArrayAt.fn
    let (k,h) := h.allocate (record p g)
    ({a with proxies:=⟨p,i,j,trap,f,some (k,g)⟩::a.proxies},k,h)
  else
    ({a with proxies:=⟨p,i,j,trap,f,none⟩::a.proxies},p,h)

def Registry.make (a : Registry) (h : Memory) : Init → Option (Registry × Nat × Memory)
  | .empty => some (a.newArray h)
  | .plain =>
    let (i,t) := h.allocate plain
    some ({a with plainIds:=i::a.plainIds},i,t)
  | .proxy revocable requested trap => do
    if revocable then guard (checkedField h proxyCtor revocableKey (.object revocableId))
    let (b,i,t) ← match requested with
      | none => some (a.newArray h)
      | some x => (lookup h x).map (fun id => (a,id,h))
    guard (b.arrays.contains i || b.plainIds.contains i || (b.entry i).isSome)
    guard (trap == .none || b.arrays.contains i)
    return b.newProxy t i revocable trap

theorem revoked_link {a : Registry} {p : Entry} {i h t}
    (found : a.entry i = some p) (done : p.call h = some t) : a.link t i = .revoked := by
  rw [Registry.link,found]
  exact ite_eq_right (Bool.eq_false_iff.mp (revoked done).2.1)
end JsProof.Test262.ArrayConcatProxy
