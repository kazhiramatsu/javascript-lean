import Test262IteratorZipRowsHeap

/-!
A fresh cursor per @@iterator invocation, with independent state even
when a source is reused. String iteration decodes the original UTF-16
units via Strings.Iteration.resume. Array iteration uses ordinary reads
and the shared Array Iterator state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

def cursor (h : Memory) (proto : ObjectId) (c : Cursor) : Answer :=
  let (id,t) := h.allocate {prototype := some proto}
  let d := data t
  (.normal (.object id),save t {d with cursors := (id,c)::d.cursors})

def advance (h : Memory) (id : ObjectId) (c : Cursor) : Memory :=
  save h {data h with cursors := (id,c)::(data h).cursors}

def fromText (h : Memory) (id : ObjectId) (c : Strings.Iteration.Cursor) : Answer :=
  let step := Strings.Iteration.resume c
  let v : V := step.value.elim .undef (fun s => .primitive (.text s))
  let (i,t) := IteratorResult.create h 0 v step.value.isNone
  (.normal (.object i),advance t id (.text step.after))

def arrayOps : Indexed.Ops (Helper.Cell State) := Indexed.plain ⟨0,arrayProto⟩

def fromArray (h : Memory) (id : ObjectId) (c : Indexed.Cursor) : Answer :=
  match Indexed.next arrayOps ⟨h,c⟩ with
  | none => stuck h
  | some (i,w) => (.normal (.object i),advance w.heap id (.array w.cursor))

def getter (h : Memory) (self : ObjectId) (g : Getter) : Answer :=
  let s := match g.tag with
    | none => h
    | some msg => save h {data h with log := msg::(data h).log}
  match edit s self g.edit with
  | none => stuck s
  | some t =>
    match g.result with
    | none =>
      let (e,u) := t.allocate {prototype := some IteratorZip.testProto}
      (.throwValue (.object e),u)
    | some xs =>
      match dense t xs with
      | some (v,u) => (.normal v,u)
      | none => stuck t

def apply (h : Memory) (f id : ObjectId) : Answer :=
  if f = valuesId then cursor h arrayIterProto (.array (Indexed.start h id .value).cursor)
  else if f = stringIterator then
    match findId id (data h).strings with
    | some s => cursor h stringCursor (.text (.ready s))
    | none => stuck h
  else if f = cursorNext then
    match findId id (data h).cursors with
    | some (.array c) => fromArray h id c
    | _ => stuck h
  else if f = stringNext then
    match findId id (data h).cursors with
    | some (.text c) => fromText h id c
    | _ => stuck h
  else
    match findId f (data h).getters with
    | some g => getter h id g
    | none => stuck h

def hooks : Hooks (Helper.Cell State) where
  call f self args h :=
    match self,args with
    | .object id,[] => apply h f id
    | _,_ => stuck h
  callable h f := f == valuesId || f == stringIterator || f == cursorNext || f == stringNext ||
    (findId f (data h).getters).isSome

theorem text_step (h id c) :
    ∃ step i t, Strings.Iteration.Advances c step ∧
      IteratorResult.Created h 0 (step.value.elim .undef (fun s => .primitive (.text s)))
        step.value.isNone i t ∧
      fromText h id c = (.normal (.object i),advance t id (.text step.after)) :=
  ⟨_,_,_,Strings.Iteration.advances _,IteratorResult.created _ _ _ _,rfl⟩

theorem array_step {h id c i t} (ok : fromArray h id c = (.normal (.object i),t)) :
    ∃ w, Indexed.Step arrayOps ⟨h,c⟩ (i,w) ∧ t = advance w.heap id (.array w.cursor) := by
  rw [fromArray] at ok
  split at ok
  · cases ok
  next _ w hit =>
    cases ok
    exact ⟨_,Indexed.step_iff.mp hit,rfl⟩

end JsProof.Test262.IteratorZipRows
