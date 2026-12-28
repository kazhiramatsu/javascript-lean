import Test262ArrayHasRead

/-!
The helper exposes has as a data property. Any other trap is
forbidden and cannot produce a normal proof. The call receives the
actual handler, array prototype and exact string or symbol key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open ArrayHost (methodName methodRef)

def append (h : Memory) (k : Key) : Memory := {h with extra:=k::h.extra}

def member (h : Memory) (k : Key) : Option (Outcome Events V) :=
  (search h arrayProto k h.nodes.length).map fun x => (.normal (flag x.isSome),append h k)

def lookup (h : Memory) (i : ObjectId) : Option (Outcome Events (Option ObjectId)) :=
  if i = handler ∧ Indexed.read h handler hasKey = some (.object trap) then
    some (.normal (some trap),h)
  else none

def readKey : V → Option Key
  | .primitive (.text s) => some (.string s)
  | .symbol i => some (.symbol i)
  | _ => none

def invoke (h : Memory) (fn : ObjectId) (self : V) : List V → Option (Outcome Events V)
  | [.object t,v] => do
    guard (decide (fn = trap ∧ self = .object handler ∧ t = arrayProto))
    member h (← readKey v)
  | _ => none

def hooks : Proxies.Presence.Hooks Events := ⟨link,lookup,invoke⟩

def trapped (h : Memory) (k : Key) :=
  Proxies.Presence.run hooks h proxyId k

def has (h : Memory) (i : ObjectId) (k : Key) : Option (Outcome Events Bool) := do
  guard (decide (i = source))
  let o ← h.node i
  if (o.own k).isSome then return (.normal true,h)
  guard (decide (o.prototype = some proxyId))
  trapped h k

def Asked (h : Memory) (k : Key) (t : Memory) :=
  (∃ o, h.node source = some o ∧ o.own k = none ∧ o.prototype = some proxyId) ∧
    Get ArraySize.inert h handler hasKey (.object handler) h.nodes.length
      (.normal (.object trap),h) ∧
    Proxies.Presence.Executed hooks h proxyId k (.normal false,t) ∧
    Search h arrayProto k h.nodes.length none ∧ t = append h k

variable {h t : Memory} {k : Key} {i : ObjectId}

theorem has_call (h : Memory) (k : Key) :
    hooks.call h trap (.object handler) [.object arrayProto,Proxies.Presence.keyValue k] =
      member h k := by
  cases k <;> rfl

theorem direct_trap (h : Memory) (k : Key) :
    trapped h k = if Indexed.read h handler hasKey = some (.object trap) then
      Outcome.after (member h k) (Proxies.Presence.settle arrayProto k) else none := by
  by_cases hit : Indexed.read h handler hasKey = some (.object trap)
  · have seen : hooks.method h handler = some (.normal (some trap),h) :=
      ite_eq_left ⟨rfl,hit⟩
    rw [ite_eq_left hit,trapped,Proxies.Presence.run]
    change Outcome.after (hooks.method h handler) _ = _
    rw [seen]
    change Outcome.after (hooks.call h trap _ _) _ = _
    rw [has_call]
  · have seen : hooks.method h handler = none := ite_eq_right (fun yes => hit yes.2)
    rw [ite_eq_right hit,trapped,Proxies.Presence.run]
    change Outcome.after (hooks.method h handler) _ = _
    rw [seen];rfl

theorem member_miss (ok : trapped h k = some (.normal false,t)) :
    Get ArraySize.inert h handler hasKey (.object handler) h.nodes.length
      (.normal (.object trap),h) ∧
    Search h arrayProto k h.nodes.length none ∧ t = append h k := by
  rw [direct_trap] at ok
  split at ok
  next actual =>
    refine ⟨Indexed.get_data actual _,?_⟩
    obtain ⟨⟨status,u⟩,logged,last⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨hit,ran,eq⟩ := Assign.map_some logged
    cases eq
    cases hit with
    | none =>
      have settled := Proxies.Presence.settle_iff.mp last
      cases settled
      exact ⟨search_iff.mpr ran,rfl⟩
    | some => cases last
  next => cases ok

theorem asked (ok : has h i k = some (.normal false,t)) : i = source ∧ Asked h k t := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  cases of_decide_eq_true (guarded valid)
  obtain ⟨o,node,rest⟩ := unpack rest
  cases absent : o.own k with
  | some => rw [absent] at rest;cases rest
  | none =>
    rw [absent] at rest
    obtain ⟨_,parent,ran⟩ := unpack rest
    obtain ⟨seen,hit,last⟩ := member_miss ran
    exact ⟨rfl,⟨o,node,absent,of_decide_eq_true (guarded parent)⟩,
      seen,Proxies.Presence.run_iff.mp ran,hit,last⟩
end JsProof.Test262.ArrayHas
