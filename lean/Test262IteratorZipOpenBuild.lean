import Test262IteratorZipOpenSyntax

/-!
Construct fresh objects for method capture, outer iterators and padding.
The private closure table is disjoint from the receiver-checked table
of subject methods. A getter for return is an accessor from creation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto answer log stuck)
open IteratorDraft (ctor arrayProto valuesId)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

def subjects : List Subject → Memory → Option Memory
  | [],h => some h
  | item::rest,h => do
    guard (IteratorZip.find item.name (data h).vars).isNone
    let t := IteratorZip.install h item.name (.literal item.next item.close)
    if !item.getter then subjects rest t
    else
      let id ← IteratorZip.find item.name (data t).vars
      let obj ← t.node id
      let some (.data (.object f) ..) := obj.own returnKey | none
      subjects rest (t.setNode id (obj.put returnKey (.accessor (some f) none true true)))

def Builder.allocate (b : Builder) (obj : Object) : ObjectId × Builder :=
  let (id,t) := b.heap.allocate obj
  (id,{b with heap := t})

def Builder.method (b : Builder) (f : Closure) : ObjectId × Builder :=
  let (id,t) := b.allocate routine
  (id,{t with functions := (id,f)::t.functions})

def Builder.field (b : Builder) : Slot → Descriptor × Builder
  | .data v => (.fresh v,b)
  | .method f =>
    let (id,t) := b.method f
    (.fresh (.object id),t)
  | .getter f =>
    let (id,t) := b.method f
    (.accessor (some id) none true true,t)

def props (b : Builder) (obj : Object) : List (Key × Slot) → Object × Builder
  | [] => (obj,b)
  | (k,slot)::tail =>
    let (d,t) := b.field slot
    props t (obj.put k d) tail

def Builder.literal (b : Builder) (entries : List (Key × Slot)) : ObjectId × Builder :=
  let (obj,t) := props b root entries
  t.allocate obj

def Builder.ref (b : Builder) (name : String) : Option V := do
  return .object (← IteratorZip.find name (data b.heap).vars)

def Builder.dense (b : Builder) (xs : List V) : Option (ObjectId × Builder) := do
  let obj ← Arrays.literal (some arrayProto) (xs.map some)
  return b.allocate obj

def method (m : IteratorZip.Method) : Closure := ⟨m.message,.literal m.reply⟩
def bomb : Closure := ⟨none,.literal (.raises .expected)⟩
def self : Closure := ⟨none,.returnsSelf⟩
def iter := Key.symbol symbol

def broken (b : Builder) : Bad → V × Builder
  | .text s => (.primitive (.text s),b)
  | bad =>
    let slot := match bad with
      | .iteratorGetter => (iter, Slot.getter bomb)
      | .iteratorCall => (iter, Slot.method bomb)
      | _ => (nextKey, Slot.getter bomb)
    let (i,t) := b.literal [slot]
    (.object i,t)

def capture (b : Builder) (vs : List V) : Option (ObjectId × Builder) := do
  let (items,t) ← b.dense vs
  guard (Indexed.read t.heap items (key "values") = some (.object valuesId))
  let (status,h) := IteratorZip.cursor t.heap items
  let .normal v := status | none
  let .object id := v | none
  return (id,{t with heap := h})

def outer (b : Builder) (advance finish : Text) (bad : Option Bad) : Option Site := do
  let first ← b.ref "first"
  let second ← b.ref "second"
  let (vs,b) := match bad with
    | some x =>
      let (v,t) := broken b x
      ([first,second,v],t)
    | none => ([first,second],b)
  let (id,b) ← capture b vs
  let (src,t) := b.literal [
    (iter,.method self),
    (nextKey,.method ⟨some advance,.outer id bad.isNone⟩),
    (returnKey,.method ⟨some finish,.literal (.raises .test)⟩)]
  return {builder := t,source := src}

def order (b : Builder) (it m p : Text) (arg : Datum) : Option Site := do
  let (src,b) := b.literal [(iter,.method ⟨some it,.returnsSelf⟩),
    (nextKey,.method ⟨none,.literal (.result true)⟩)]
  let (empty,b) ← b.dense []
  let (opt,b) := b.literal [
    (Zip.modeKey,.getter ⟨some m,.returnsValue (.primitive arg)⟩),
    (Zip.paddingKey,.getter ⟨some p,.returnsValue (.object empty)⟩)]
  return {builder := b,source := src,options := .object opt}
end JsProof.Test262.IteratorZipOpen
