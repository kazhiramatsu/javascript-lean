import Test262AsyncIteratorTwinRead

/-!
Both public promises inhabit one ordinary heap. An issued identity
is paired with a separate internal capability address. The lexical
binding named p is checked at each use, before the next local write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorTwin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (Ready)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn attach unit)
open AsyncIteratorClose (leaving leaveRequest)
open Assignment.Closing (returnKey)

def ctorId := control
def protoId := IteratorCells.Id.expected
def prototypeKey := key "prototype"
def constructor := plain.put prototypeKey (.data (.object protoId) false false false)
def proto := plain.put (key "constructor") (.data (.object ctorId) true false true)
def initial := IteratorCells.realm plain constructor proto plain plain {}
def promise : Object := { prototype:=some protoId }

def prototype (h : Memory) : Option Nat := do
  let .object i ← Indexed.read h ctorId prototypeKey | none
  return i

def examine (h : Memory) (v : V) : Option Unit := do
  let .object id := v | none
  let proto ← prototype h
  let .true ← Lineage.contains h id proto | none
  let (.normal parent,u) ← Lineage.objectGet IteratorCells.wrappers h v | none
  let actual ← prototype u
  guard (decide (parent = .object actual))

theorem examined {h id} (ok : examine h (.object id) = some ()) :
    ∃ p o, (∀ call, Get call h ctorId prototypeKey (.object ctorId) h.nodes.length
        (.normal (.object p),h)) ∧ Reach h id p ∧ h.node id = some o ∧ o.prototype = some p := by
  obtain ⟨p,get,ok⟩ := unpack ok
  obtain ⟨visited,walk,ok⟩ := unpack ok
  cases visited with
  | false => cases ok
  | true =>
    obtain ⟨⟨out,u⟩,read,ok⟩ := unpack ok
    cases out with
    | normal value =>
      rw [Lineage.object_agrees] at read
      obtain ⟨o,node,eq⟩ := Lineage.direct_iff.mp read
      cases eq
      obtain ⟨actual,after,ok⟩ := unpack ok
      cases Option.some.inj (after.symm.trans get)
      have parent := of_decide_eq_true (guarded ok)
      have same : o.prototype = some p := by
        cases path : o.prototype with
        | none => rw [path] at parent;cases parent
        | some q => rw [path] at parent;cases parent;rfl
      obtain ⟨base,t,got⟩ := unpack get
      cases base with
      | object => cases got;exact ⟨_,o,Indexed.get_data t,(Lineage.contains_iff walk).mp rfl,node,same⟩
      | _ => cases got
    | _ => cases ok

inductive Which where
  | first
  | second
  deriving DecidableEq

structure Lane where
  id : ObjectId
  dst : Nat
  ready : Ready
  waiting : Option Nat := none

structure Pool where
  heap : Memory := initial
  binding : Option ObjectId := none
  first : Option Lane := none
  second : Option Lane := none
  observations : List ObjectId := []
  calls : List (List V) := []
  closing : Bool := false
  resumed : Bool := false

def Pool.atSlot (pool : Pool) : Which → Option Lane
  | .first => pool.first
  | .second => pool.second

def Pool.commit (pool : Pool) (side : Which) (a : Lane) :=
  match side with
  | .first => {pool with first:=some a}
  | .second => {pool with second:=some a}

theorem own (pool : Pool) (side : Which) (a : Lane) :
    (pool.commit side a).atSlot side = some a := by cases side <;> rfl

theorem other {side q : Which} (distinct : q ≠ side) (pool : Pool) (a : Lane) :
    (pool.commit side a).atSlot q = pool.atSlot q := by
  cases side <;> cases q <;> first | rfl | exact False.elim (distinct rfl)
end JsProof.Test262.AsyncIteratorTwin
