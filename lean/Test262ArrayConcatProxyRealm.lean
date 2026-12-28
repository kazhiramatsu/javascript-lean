import Test262ArrayConcatProxyRead

/-!
An internal proxy cell represents [[ProxyTarget]], [[ProxyHandler]] and
its unique revoker's live bit. Ordinary property reads never target
this cell. The revocable result is a separate ordinary record.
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

set_option exponentiation.threshold 4096

def proxyCtor := 31
def revocableId := 32
def numberCtor := 33
def maximum := num ArraySearch.limit
def maximumKey := key "MAX_SAFE_INTEGER"
def revocableKey := key "revocable"
def proxyKey := key "proxy"
def revokeKey := key "revoke"
def getKey := key "get"
def privateKey := key "handler"

def initial : Memory :=
  let h := ArrayConcatItems.initial (literal []) plain plain
  let proxy := ArrayAt.fn.put revocableKey (.data (.object revocableId) true false true)
  let number := ArrayAt.fn.put maximumKey (.data maximum false false false)
  {h with nodes:=h.nodes ++ [proxy,ArrayAt.fn,number]}

theorem installed :
    Reads initial proxyCtor revocableKey (.object revocableId) ∧
    Reads initial numberCtor maximumKey maximum ∧
    Reads initial symbolCtor (key "isConcatSpreadable") (.symbol spread) :=
  ⟨checked_get rfl,checked_get rfl,checked_get rfl⟩

structure Entry where
  proxy : Nat
  target : Nat
  handler : Nat
  trap : Trap
  funId : Nat
  pair : Option (Nat × Nat)

def record (i f : Nat) :=
  (plain.put proxyKey (.fresh (.object i))).put revokeKey (.fresh (.object f))

def cell (target handler : Nat) : Object :=
  {prototype:=some target, properties:=[(privateKey,.fresh (.object handler))]}

def Entry.live (p : Entry) (h : Memory) :=
  decide (h.node p.proxy = some (cell p.target p.handler))

def Entry.revoke (p : Entry) (h : Memory) :=
  if p.live h then h.setNode p.proxy {} else h

def Entry.off (p : Entry) (h : Memory) := p.live h = false

theorem off_after (p : Entry) (h : Memory) : p.off (p.revoke h) := by
  unfold Entry.off Entry.live Entry.revoke
  cases on : p.live h with
  | false => exact on
  | true =>
    have eq := of_decide_eq_true on
    rw [ite_eq_left rfl,Heap.node_setNode eq]
    exact decide_eq_false (fun bad => nomatch bad)

theorem once (p : Entry) (h : Memory) : p.revoke (p.revoke h) = p.revoke h := by
  have dead := off_after p h
  change p.live (p.revoke h) = false at dead
  rw [Entry.revoke,dead]
  rfl

def Entry.call (p : Entry) (h : Memory) : Option Memory := do
  let (i,f) ← p.pair
  guard (checkedField h i revokeKey (.object f))
  return p.revoke h

theorem revoked {p : Entry} {h t} (ok : p.call h = some t) :
    (∃ i f, p.pair = some (i,f) ∧ Reads h i revokeKey (.object f)) ∧ p.off t ∧ t = p.revoke h := by
  obtain ⟨⟨i,f⟩,pair,ok⟩ := unpack ok
  obtain ⟨_,found,ok⟩ := unpack ok
  cases ok
  exact ⟨⟨i,f,pair,checked_get (guarded found)⟩,off_after p h,rfl⟩
end JsProof.Test262.ArrayConcatProxy
