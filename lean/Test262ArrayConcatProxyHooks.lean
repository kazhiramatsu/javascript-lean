import Test262ArrayConcatProxyRegistry

/-!
The only installed getter traps either spoof the length or revoke their
own proxy before reading the original target. Invalid callback contexts
poison the state, so an unsupported operation cannot certify a TypeError.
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


abbrev Reply := Outcome State V

def unsupported {α : Type} (h : Memory) : Outcome State α :=
  (.typeError,{h with extra:={h.extra with bad:=true}})

def choose (h : Memory) (j : Nat) (m : Proxies.Method) : Outcome State (Option Nat) :=
  if m = .read then
    match Objects.get ArrayCopy.inactive h j getKey (.object j) h.nodes.length with
    | some (.normal (.primitive .undef),t) => (.normal none,t)
    | some (.normal (.object f),t) => (.normal (some f),t)
    | _ => unsupported h
  else unsupported h

def Entry.trapBody (p : Entry) (h : Memory) (k : Key) : Option Reply :=
  match p.trap with
  | .none => Option.none
  | .maximum => do
    if k = lengthKey then
      guard (checkedField h numberCtor maximumKey maximum)
      return (.normal maximum,h)
    return (.normal .undef,h)
  | .revokeOnSymbol => do
    guard (checkedField h symbolCtor (key "isConcatSpreadable") (.symbol spread))
    let u ← if k = spreadKey then p.call h else some h
    Objects.get ArrayCopy.inactive u p.target k (.object p.target) u.nodes.length

def Registry.handlerFor (a : Registry) (j : Nat) :=
  a.proxies.find? fun p => decide (p.handler = j)

def Registry.call (a : Registry) (h : Memory) (f j i : Nat) (k : Key) (_ : V) : Reply :=
  match a.handlerFor j with
  | none => unsupported h
  | some p =>
    if p.funId = f ∧ p.target = i then (p.trapBody h k).getD (unsupported h)
    else unsupported h

def Registry.hooks (a : Registry) : Proxies.Hooks State :=
  {Proxies.inert with link:=a.link, lookup:=choose, read:=a.call}

theorem revoke_then_get {p : Entry} {h : Memory} {out}
    (body : p.trap = .revokeOnSymbol) (ok : p.trapBody h spreadKey = some out) :
    Reads h symbolCtor (key "isConcatSpreadable") (.symbol spread) ∧
    ∃ u, p.call h = some u ∧ p.off u ∧
      Get ArrayCopy.inactive u p.target spreadKey (.object p.target) u.nodes.length out := by
  rw [Entry.trapBody,body] at ok
  obtain ⟨_,symbol,ok⟩ := unpack ok
  obtain ⟨u,done,ok⟩ := unpack ok
  exact ⟨checked_get (guarded symbol),u,done,(revoked done).2.1,get_iff.mpr ok⟩

theorem call_effect {a : Registry} {p : Entry} {h out f j i k r}
    (resolve : a.handlerFor j = some p)
    (ids : p.funId = f ∧ p.target = i)
    (body : p.trapBody h k = some out) : a.hooks.read h f j i k r = out := by
  change a.call h f j i k r = _
  rw [Registry.call,resolve]
  exact (ite_eq_left ids).trans (by rw [body];rfl)

theorem length_only {p : Entry} {h : Memory}
    (spoof : p.trap = .maximum) (valid : checkedField h numberCtor maximumKey maximum = true) :
    p.trapBody h spreadKey = some (.normal .undef,h) ∧
    p.trapBody h lengthKey = some (.normal maximum,h) := by
  constructor
  · rw [Entry.trapBody,spoof];rfl
  · rw [Entry.trapBody,spoof]
    dsimp only
    rw [ite_eq_left rfl,valid]
    rfl
end JsProof.Test262.ArrayConcatProxy
