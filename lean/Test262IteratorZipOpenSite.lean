import Test262IteratorZipOpenBuild

/-!
A positional or keyed padding argument is evaluated before the call.
Prepare custom result accessors, ordinary keyed objects and the live
Proxy over an ordinary target used by the own-descriptor probe.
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

def padNext (b : Builder) : PaddingNext → Closure × Builder
  | .method m => (method m,b)
  | .doneGetter tag =>
    let (o,t) := props b root [
      (IteratorResult.doneKey,.getter bomb),
      (IteratorResult.valueKey,.getter ⟨some tag,.literal .empty⟩)]
    (⟨none,.result o⟩,t)
  | .valueGetter =>
    let (o,t) := props b root [
      (IteratorResult.doneKey,.data (flag false)),
      (IteratorResult.valueKey,.getter bomb)]
    (⟨none,.result o⟩,t)

def padObject (b : Builder) : Padding → ObjectId × Builder
  | .keyed a second c =>
    b.literal [(key "first",.getter (method a)),(key "second",.getter (method second)),
      (key "third",.getter (method c))]
  | .iterable early n finish =>
    let (next,t) := padNext b n
    t.literal [(iter,.method (if early then bomb else self)),
      (nextKey,.method next),(returnKey,.method (method finish))]

def padSource (b : Builder) (keyed : Bool) : Option (ObjectId × Builder) := do
  let v ← b.ref "first"
  let w ← b.ref "second"
  let x ← b.ref "third"
  if keyed then return b.literal [
    (key "first",.data v),(key "second",.data w),(key "third",.data x)]
  else b.dense [v,w,x]

def padSite (b : Builder) (mode : Text) (p : Padding) : Option Site := do
  let (pad,t) := padObject b p
  let (src,t) ← padSource t (Input.padding mode p).isKeyed
  let (options,t) := t.literal [
    (Zip.modeKey,.data (.primitive (.text mode))),(Zip.paddingKey,.data (.object pad))]
  return {builder := t,source := src,options := .object options}

def keyed (b : Builder) (bad : Bad) : Option Site := do
  let v ← b.ref "first"
  let w ← b.ref "second"
  let (x,t) := broken b bad
  let (src,u) := t.literal [
    (key "first",.data v),(key "second",.data w),(key "badIterator",.data x)]
  return {builder := u,source := src}

def accessor (b : Builder) (index : Nat) : Option Site := do
  let x ← b.ref "symbol"
  let v ← b.ref "first"
  let w ← b.ref "second"
  let y ← b.ref "arrayIndex"
  let (src,t) := b.literal [(.symbol 3,.data x),
    (key "first",.data v),(key "second",.data w),
    (key "third",.getter bomb),(Assign.indexKey index,.data y)]
  return {builder := t,source := src}

def proxy (b : Builder) (failure : Text) : Option Site := do
  let v ← b.ref "first"
  let w ← b.ref "second"
  let (target,t) := b.literal [(key "first",.data v),(key "second",.data w),
    (key "third",.data (.primitive .null))]
  let (fn,t) := t.allocate routine
  let (handler,t) := t.literal [(key "getOwnPropertyDescriptor",.data (.object fn))]
  let (i,t) := t.allocate root
  return {builder := t,source := i,trap := some ⟨i,target,handler,failure⟩}

def setup (b : Builder) : Input → Option Site
  | .order i m p d => order b i m p d
  | .outer n r bad => outer b n r bad
  | .keyed bad => keyed b bad
  | .property j => accessor b j
  | .descriptor fail => proxy b fail
  | .padding mode pad => padSite b mode pad
end JsProof.Test262.IteratorZipOpen
