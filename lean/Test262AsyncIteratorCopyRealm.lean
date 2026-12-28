import Test262AsyncIteratorCopyRead

/-!
Project data descriptors from a pristine realm. Preserve independent
heap identities for each resolved native promise. None of the admitted
sources reads the constructor of those promises or compares their
identities. String iteration uses the unboxed primitive for Call.
Indexed writes to an inherited prototype occur before the first box.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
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

def identityMethod := IteratorCells.Id.repeated
def asyncKey := Key.symbol Symbols.Constant.asyncIterator.id

structure InputState where
  heap : Memory
  promises : List (Nat × Nat) := []

def realm (o : Object) (state : State) : InputState :=
  let h := IteratorCells.realm o plain plain plain plain state
  let proto := IteratorCells.iteratorPrototype.put iteratorKey
    (.data (.object identityMethod) true false true)
  ⟨h.setNode iterProto proto,[]⟩

def materialize (s : InputState) : Cell → V × InputState
  | .scalar n => (ArrayFrom.index n,s)
  | .promise n =>
    let (i,t) := s.heap.allocate plain
    (.object i,⟨t,(i,n)::s.promises⟩)

theorem promised (s : InputState) (n : Nat) :
    let entry := materialize s (.promise n)
    entry.1 = .object s.heap.nodes.length ∧ s.heap.node s.heap.nodes.length = none ∧
    entry.2.heap.node s.heap.nodes.length = some plain ∧
    entry.2.promises = (s.heap.nodes.length,n)::s.promises :=
  ⟨rfl,Heap.allocate_fresh s.heap plain,Heap.node_allocate s.heap plain,rfl⟩

def values (s : InputState) : List Cell → Arrays.Slots × InputState
  | [] => ([],s)
  | v::vs =>
    let (x,t) := materialize s v
    let (xs,u) := values t vs
    (some x :: xs,u)

def members (s : InputState) (o : Object) : Entries → InputState
  | [] => {s with heap:=s.heap.setNode source o}
  | (k,d)::xs =>
    let (v,t) := materialize s d
    members t (o.put (indexKey k) (.fresh v)) xs

def plainInput (o : Object) (len : Option Nat) (xs : Entries) :=
  let data := match len with
    | none => o
    | some n => o.put lengthKey (.fresh (ArrayFrom.index n))
  members (realm plain {}) data xs

def Box.scalar : Box → V
  | .big => .primitive (.big 1)
  | .boolean => .primitive (.flag true)
  | .number => ArrayFrom.index 1
  | .symbol => .symbol 200

def Input.evaluate : Input → Option (V × InputState)
  | .array xs existing => do
    let (slots,s) := values (realm IteratorCells.plain {}) xs
    let array ← Arrays.literal (some arrayProto) slots
    let h := s.heap.setNode source array
    if existing then
      let some (.object fn) := Indexed.read h source iteratorKey | none
      guard (fn = arrayIter)
      let (.normal v,t) := IteratorCells.invoke fn (.object source) [] h | none
      return (v,{s with heap:=t})
    return (.object source,{s with heap:=h})
  | .text chars => some (.primitive (.text chars),realm IteratorCells.plain {})
  | .buffer n =>
    some (.object source,realm {prototype:=some IteratorCells.Id.bufferProto} {byteLength:=some n})
  | .plain n xs nullPrototype =>
    some (.object source,plainInput (if nullPrototype then {} else IteratorCells.plain) n xs)
  | .boxed k n xs => some (k.scalar,plainInput IteratorCells.plain (some n) xs)
  | .function xs =>
    let fn := IteratorCells.plain.put lengthKey (.data (ArrayFrom.index 2) false false true)
    some (.object source,plainInput fn none xs)

def prototype : V → Option Nat
  | .primitive (.text _) => some stringProto
  | .primitive (.big _) | .primitive (.flag _) | .primitive (.number _) | .symbol _ => some source
  | _ => none

def remember (s : State) (i : Nat) (v : V) := {s with wrapped:=some (i,v)}

def receiver (h : Memory) (v : V) : Option (ObjectId × Memory) :=
  match v with
  | .object id => some (id,h)
  | _ => do
    let (.normal id,t) ← Assign.freshBox prototype remember h v | none
    return (id,t)

theorem fresh_receiver {h v i t} (ok : receiver h v = some (i,t)) :
    (v = .object i ∧ t = h) ∨
    (∃ o, Assign.wrapper prototype v = some o ∧ h.node i = none ∧
      t.node i = some o ∧ t.extra.wrapped = some (i,v)) := by
  unfold receiver at ok
  split at ok
  · cases ok;exact .inl ⟨rfl,rfl⟩
  · obtain ⟨⟨out,u⟩,alloc,rest⟩ := unpack ok
    cases out with
    | normal id =>
      cases rest
      obtain ⟨_,o,wrapped,eq,fresh,stored,extra,_⟩ := Assign.freshBox_effect alloc
      cases eq
      exact .inr ⟨o,wrapped,fresh,stored,congrArg State.wrapped extra⟩
    | _ => cases rest
end JsProof.Test262.AsyncIteratorCopy
