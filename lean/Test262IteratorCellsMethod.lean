import Test262IteratorCellsRealm

/-!
An array iterator keeps its own cursor but reads from the shared
heap after the preceding callback. A String iterator keeps the
unconsumed UTF-16 suffix. A closed iterator never consults the source.
The mapper error is recorded before the close operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (small equal expected instanceOf)
open IteratorCopy.Read (endObject)
open IteratorMap.Read (copy aliasName)

def bad (h : Memory) : Outcome State V :=
  (.typeError,{h with extra:={h.extra with bad:=true}})

def activate (h : Memory) (cursor : Iterator) : Outcome State V :=
  let (i,t) := h.allocate {prototype:=some Id.iterProto}
  (.normal (.object i),{t with extra:={t.extra with active:=some (i,cursor)}})

def nextArray (h : Memory) (i : ObjectId) (s : Indexed.Cursor) : Outcome State V :=
  match Indexed.resume25 layout ⟨h,s⟩ with
  | none => bad h
  | some (j,t) =>
    (.normal (.object j),{t.heap with
      extra:={t.heap.extra with active:=some (i,.array t.cursor)}})

def nextString (h : Memory) (i : ObjectId) (c : Strings.Iteration.Cursor) : Outcome State V :=
  let r := Strings.Iteration.resume c
  let v := match r.value with
    | none => Value.undef
    | some text => .primitive (.text text)
  let (j,t) := IteratorResult.create h Id.root v r.value.isNone
  (.normal (.object j),{t with extra:={t.extra with active:=some (i,.string r.after)}})

def advance (h : Memory) (self : V) : Outcome State V :=
  match h.extra.active with
  | none => bad h
  | some (i,it) =>
    if self ≠ .object i then bad h
    else match it with
    | .array cursor => nextArray h i cursor
    | .string chars => nextString h i chars

def thrown (h : Memory) : Outcome State V :=
  let (i,t) := h.allocate {prototype:=some Id.errorProto}
  (.throwValue (.object i),{t with extra:={t.extra with error:=some i}})

def invoke : Calls State := fun fn self args h =>
  if fn = Id.arrayIter ∧ self = .object Id.source ∧ args = [] then
    activate h (.array ⟨some Id.source,.value,0⟩)
  else if fn = Id.stringIter ∧ args = [] then
    match self with
    | .primitive (.text chars) => activate h (.string (.ready chars))
    | _ => bad h
  else if fn = Id.next ∧ args = [] then advance h self
  else if fn = Id.throwFn then
    match args with
    | [_,_] => thrown h
    | _ => bad h
  else if fn = Id.species ∧ self = .object Id.arrayCtor ∧ args = [] then (.normal self,h)
  else bad h

def hooks (call : Calls State) : Hooks State where
  call := call
  callable _ fn := decide (Id.arrayIter ≤ fn ∧ fn ≤ Id.species)

theorem array_step {h i c j t}
    (ok : nextArray h i c = (.normal (.object j),t)) :
    ∃ u, Indexed.Step (Indexed.plain layout) ⟨h,c⟩ (j,u) ∧
      t.nodes = u.heap.nodes ∧ t.extra.active = some (i,.array u.cursor) := by
  rw [nextArray] at ok
  cases ran : Indexed.resume25 layout (⟨h,c⟩ : Indexed.World State) with
  | none => rw [ran] at ok;cases ok
  | some x =>
    obtain ⟨a,u⟩ := x
    rw [ran] at ok;cases ok
    exact ⟨u,Indexed.pure_step.mp ran,rfl,rfl⟩

theorem string_step (h : Memory) (i : ObjectId) (c : Strings.Iteration.Cursor) :
    let out := nextString h i c
    ∃ r, Strings.Iteration.Advances c r ∧ out.2.extra.active = some (i,.string r.after) ∧
      out.1 = .normal (.object h.nodes.length) ∧
      out.2.node h.nodes.length = some (IteratorResult.object Id.root
        (match r.value with | none => .undef | some s => .primitive (.text s)) r.value.isNone) :=
  ⟨_,Strings.Iteration.advances c,rfl,rfl,Heap.node_allocate ..⟩

theorem unboxed (h : Memory) (s : Text) :
    invoke Id.stringIter (.primitive (.text s)) [] h = activate h (.string (.ready s)) ∧
    (∀ i, invoke Id.stringIter (.object i) [] h = bad h) := ⟨rfl,fun _ => rfl⟩
end JsProof.Test262.IteratorCells
