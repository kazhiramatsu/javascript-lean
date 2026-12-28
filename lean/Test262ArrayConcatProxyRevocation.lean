import Test262ArrayConcatProxyAccess

/-!
Separate revocation after a successful trap lookup from revocation
before the internal method starts. The old target is used for validation.
The subsequent IsArray uses the current proxy slots.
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

theorem unchanged {u t : Memory} {i k r n v}
    (read : Get ArrayCopy.inactive u i k r n (.normal v,t)) : u = t := by
  obtain ⟨hit,_,seen⟩ := read
  generalize eq : hit.map Found.descriptor = d at seen
  cases seen <;> rfl

theorem revoked_inside {p : Entry} {a : Registry} {i : Nat} {h t : Memory} {o : Object}
    (slot : a.entry i = some p) (handler : a.handlerFor p.handler = some p)
    (live : a.link h i = .live p.target p.handler)
    (ordinary : a.link h p.target = .ordinary)
    (found : choose h p.handler .read = (.normal (some p.funId),h))
    (trap : p.trap = .revokeOnSymbol)
    (ok : p.trapBody h spreadKey = some (.normal .undef,t))
    (original : t.node p.target = some o)
    (valid : Proxies.honorsRead .undef (o.own spreadKey) = true) :
    p.off t ∧ a.get h i spreadKey = some (.normal .undef,t) ∧
    a.isArray t i = some (.typeError,t) ∧
    ArrayConcat.segment a.ops h (.object i) = some (.typeError,t) := by
  obtain ⟨_,u,cleared,disabled,read⟩ := revoke_then_get trap ok
  obtain rfl := unchanged read
  have answer := call_effect (f:=p.funId) (i:=p.target) (r:=.object i)
    handler ⟨rfl,rfl⟩ ok
  have seen := Proxies.Chain.checked (hooks:=a.hooks) (i:=i) (target:=p.target)
    (handler:=p.handler) (call:=ArrayCopy.inactive) (depth:=23) (h:=h)
    (u:=h) (f:=p.funId) live ordinary found answer original
  rw [valid] at seen
  exact ⟨disabled,seen,after_lookup seen (revoked_link slot cleared)⟩
end JsProof.Test262.ArrayConcatProxy
