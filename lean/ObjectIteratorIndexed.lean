import ObjectIteratorResult
import ObjectArrayCreate
import ObjectArraySearchWindow

/-!
ECMA-262 (2025) §23.1.5.1 and (2026) §§23.1.5.1–2.
One private cursor and one ordinary object heap. Length and element
operations can expose writes. The closed path never calls either.
The model below covers normally completing advances only. An absent
operation result cannot discharge a claim of a throw or success.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Indexed
variable {S : Type}


inductive Kind where
  | key | value | entry
  deriving Repr, Lean.ToExpr, DecidableEq

structure Cursor where
  source : Option ObjectId
  kind : Kind
  index : Nat

structure World (S : Type) where
  heap : Heap S
  cursor : Cursor

structure Layout where
  object : ObjectId
  array : ObjectId

structure Ops (S : Type) where
  proto : Layout
  length : World S → ObjectId → Option (Nat × World S)
  element : World S → ObjectId → Nat → Option (Value × World S)

abbrev Answer (S : Type) := ObjectId × World S
abbrev Item (S : Type) := Value × World S

def start (h : Heap S) (src : ObjectId) (k : Kind) : World S :=
  ⟨h,⟨some src,k,0⟩⟩

def stopped (w : World S) : World S :=
  {w with cursor := {w.cursor with source := none}}

def advance (w : World S) (n : Nat) : World S :=
  {w with cursor := {w.cursor with index := n+1}}

def number (n : Nat) : Value := .primitive (.number (.ofNat n))

def pair (p : Layout) (n : Nat) (v : Value) : Object :=
  Arrays.build (some p.array) 2 [some (number n),some v]

theorem pair_fields (p n v) :
    let o := pair p n v
    Arrays.literal (some p.array) [some (number n),some v] = some o ∧
    o.own (Assign.indexKey 0) = some (.fresh (number n)) ∧
    o.own (Assign.indexKey 1) = some (.fresh v) ∧
    o.own Assign.lengthKey = some (Arrays.lengthDesc 2 true) :=
  ⟨rfl,rfl,rfl,rfl⟩

def pack (p : Layout) (n : Nat) (v : Value) (w : World S) : Item S :=
  let (i,h) := w.heap.allocate (pair p n v)
  (.object i,{w with heap := h})

theorem packed (p n v) (w : World S) :
    let a := pack p n v w
    ∃ i, a.1 = .object i ∧ w.heap.node i = none ∧ a.2.heap.node i = some (pair p n v) ∧
      a.2.cursor = w.cursor ∧ a.2.heap.extra = w.heap.extra :=
  ⟨_,rfl,w.heap.allocate_fresh (pair p n v),w.heap.node_allocate _,rfl,rfl⟩

def emit (p : Layout) (w : World S) (v : Value) (done : Bool) : Answer S :=
  let (i,h) := IteratorResult.create w.heap p.object v done
  (i,{w with heap := h})

theorem emitted (p) (w : World S) (v done) :
    let a := emit p w v done
    a.2.cursor = w.cursor ∧ IteratorResult.Created w.heap p.object v done a.1 a.2.heap :=
  ⟨rfl,IteratorResult.created _ _ _ _⟩

theorem distinct_pair (p n v) (w : World S) :
    let a := pack p n v w
    let b := emit p a.2 a.1 false
    ∃ i, a.1 = .object i ∧ i ≠ b.1 ∧ b.2.heap.node i = some (pair p n v) := by
  obtain ⟨i,eq,_,own,_⟩ := packed p n v w
  have made := (emitted p (pack p n v w).2 (pack p n v w).1 false).2
  refine ⟨i,eq,?_,made.2.2.1 _ _ own⟩
  intro same
  cases same
  cases own.symm.trans made.1

def select (ops : Ops S) (a : ObjectId) (n : Nat) (w : World S) : Kind → Option (Item S)
  | .key => some (number n,w)
  | .value => ops.element w a n
  | .entry => do
    let (v,t) ← ops.element w a n
    return pack ops.proto n v t

inductive Selected (ops : Ops S) (a : ObjectId) (n : Nat) (w : World S) :
    Kind → Item S → Prop where
  | key : Selected ops a n w .key (number n,w)
  | value (read : ops.element w a n = some item) : Selected ops a n w .value item
  | entry (read : ops.element w a n = some (v,t)) :
      Selected ops a n w .entry (pack ops.proto n v t)

theorem select_iff {ops : Ops S} {a n w k item} :
    select ops a n w k = some item ↔ Selected ops a n w k item := by
  constructor
  · intro ok
    cases k with
    | key => cases ok;exact .key
    | value => exact .value ok
    | entry =>
      obtain ⟨⟨_,_⟩,read,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .entry read
  · intro picked
    cases picked with
    | key => rfl
    | value ok => exact ok
    | entry ok => rw [select,ok];rfl

theorem key_never_reads (p : Layout) (size) (read₁ read₂) (a n) (w : World S) :
    select ⟨p,size,read₁⟩ a n w .key = select ⟨p,size,read₂⟩ a n w .key := rfl

end Indexed

end JsProof.Objects.Iteration
