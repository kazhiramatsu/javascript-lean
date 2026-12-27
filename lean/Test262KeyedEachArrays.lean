import Test262KeyedEachStore

/-!
Dedicated log and expectation arrays have no aliases accessible to user
code. Only intrinsic push, shift and pop, data indices and length may be
observed. We project away Array.prototype, which contributes no numeric
keys or length overrides. The inherited methods are fixed by the reader.
The underlying ArrayEnds and ArrayEdit algorithms still perform actual
indexed reads, writes, deletion and length adjustment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

def buffer (s : State) (b : Binding) (x : String) (vs : List Datum) : Option State := do
  let o ← Arrays.literal none (vs.map fun v => some (Value.primitive v))
  let (i,h) := s.heap.allocate o
  (s.withHeap h).assign b x (.object i)

def toNumber (h : World) : V → Option (Outcome ObjectBox.State ArraySearch.Offset)
  | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
  | _ => none

def putArray (h : World) (id : ObjectId) (k : Key) (v : V) :
    Option (Outcome ObjectBox.State Unit) := do
  let (.normal true,t) ← Arrays.write (fun h => (.object global,h)) h id k v | none
  return (.normal (),t)

def eraseArray (h : World) (id : ObjectId) (k : Key) :
    Option (Outcome ObjectBox.State Unit) := do
  let (.normal true,t) ← Deletion.remove h id k | none
  return (.normal (),t)

def ops : ArrayEdit.Ops ObjectBox.State where
  base := ArraySearch.ordinary (fun _ _ _ h => (.typeError,h)) noBox toNumber
  allocate _ _ _ := none
  create _ _ _ _ := none
  put := putArray
  erase := eraseArray

def editArray (s : State) (x : String) (m : ArrayEnds.Method) (args : List V) : Option (V × State) := do
  let i ← KeyedTable.bound s.store x
  let (.normal p,t) ← ArrayEnds.prepare ops s.heap m (.object i) args | none
  let trace ← ArrayEdit.perform ops t p.script
  let .normal () := trace.result | none
  return (p.answer,s.withHeap trace.heap)

def EditedArray (s : State) (x : String) (m : ArrayEnds.Method) (args : List V)
    (v : V) (t : State) :=
  ∃ i p u trace, ObjectBox.lookup s.heap x = some (.object i) ∧
    ArrayEnds.prepare ops s.heap m (.object i) args = some (.normal p,u) ∧
    ArrayEdit.Steps ops u p.script trace ∧ trace.result = .normal () ∧
    v = p.answer ∧ t = s.withHeap trace.heap

def arraySize (s : State) (i : ObjectId) : Option Nat := do
  let o ← s.heap.node i
  let (n,true) ← Arrays.lengthOf o | none
  return n

def fromArray (s : State) (x : String) : Option State := do
  let i ← KeyedTable.bound s.store "expects"
  let n ← arraySize s i
  let src := KeyedTable.Source.iterable i n
  let (owner,h) ← KeyedTable.build ⟨.set,none⟩ s.store src
  let t := {s.store with heap := h}
  let xs ← KeyedTable.fill t .set owner src
  (s.update (t.save owner .set xs)).assign .mutableVar x (.object owner)

def FromArray (s : State) (x : String) (t : State) :=
  ∃ i n owner h xs, s.get "expects" = some (.object i) ∧ arraySize s i = some n ∧
    KeyedTable.Built ⟨.set,none⟩ s.store (.iterable i n) owner h ∧
    KeyedTable.Filled {s.store with heap := h} .set owner xs (.iterable i n) ∧
    (s.update (KeyedTable.State.save {s.store with heap := h} owner .set xs)).assign
      .mutableVar x (.object owner) = some t

variable {s t : State} {x : String} {m : ArrayEnds.Method} {args : List V} {v : V}

theorem editArray_iff : editArray s x m args = some (v,t) ↔ EditedArray s x m args v t := by
  constructor
  · intro ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨⟨r,_⟩,plan,ok⟩ := unpack ok
    cases r with
    | normal p =>
      obtain ⟨trace,ran,ok⟩ := unpack ok
      split at ok
      next result =>
        cases ok
        exact ⟨_,_,_,_,KeyedTable.bound_iff.mp bound,plan,
          ArrayEdit.perform_iff.mp ran,result,rfl,rfl⟩
      next => cases ok
    | _ => cases ok
  · rintro ⟨_,_,_,trace,bound,plan,ran,done,rfl,rfl⟩
    refine repack (KeyedTable.bound_iff.mpr bound) (repack plan
      (repack (ArrayEdit.perform_iff.mpr ran) ?_))
    rw [done];rfl

theorem fromArray_iff : fromArray s x = some t ↔ FromArray s x t := by
  constructor
  · intro ok
    obtain ⟨_,ref,ok⟩ := unpack ok
    obtain ⟨_,size,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨_,filled,ok⟩ := unpack ok
    exact ⟨_,_,_,_,_,KeyedTable.bound_iff.mp ref,size,KeyedTable.build_iff.mp made,
      KeyedTable.fill_iff.mp filled,ok⟩
  · rintro ⟨_,_,_,_,_,ref,size,made,filled,ok⟩
    exact repack (KeyedTable.bound_iff.mpr ref) (repack size
      (repack (KeyedTable.build_iff.mpr made) (repack (KeyedTable.fill_iff.mpr filled) ok)))
end JsProof.Test262.KeyedEach
