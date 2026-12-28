import Test262RegExpNewMatcherInvoke

/-! The setup writes to the real ordinary prototype or deletes
the configurable intrinsic. A later assignment on the original
instance creates or updates its own data property. The prototype
update must survive construction of the second instance. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNewMatcher
open Objects
open Values (Text)
open StringScripts (World)
open RegExpIterator (Pattern)
open StringFlags (Realm prototype matchingKey)
open RegExpDisplay.Syntax (Grammar Printed Valid display)
open RegExpMatch (Lookup Resolved resolve resolved symbol)
open RegExpModifier (Source Entered createRx)
open StringScripts (getter proto)

def initial : Realm := RegExpRecompile.realm RegExpRecompile.initial

def path := symbol "matchAll" Symbols.Constant.matchAll.id

def setup := [RegExpModifier.ctorName,RegExpModifier.proto] ++
  RegExpMatch.method prototype

def source (p : Pattern) : Source := ⟨⟨p.source,some [103]⟩,false⟩

def assign (r : Realm) (i : ObjectId) (v : Objects.Value) : Option Realm := do
  if resolve r.heap path then
    let (.normal true,t) ← set getter r.heap i matchingKey v (.object i) 3 | none
    return {r with heap := t}
  else none

structure Assigned (r : Realm) (i : ObjectId) (v : Objects.Value) (t : Realm) : Prop where
  name : Resolved r.heap path
  write : Objects.Set getter r.heap i matchingKey v (.object i) 3 (.normal true,t.heap)
  keep : t.scope = r.scope

theorem assigned (ok : assign r i v = some t) : Assigned r i v t := by
  unfold assign at ok
  split at ok
  next names =>
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next => cases tail;exact ⟨resolved names,set_iff.mpr hit,rfl⟩
    next => cases tail
  next => cases ok

def install (p : Pattern) : Option (Target × ObjectId × Realm) := do
  let (_,i,r) ← createRx initial (source p)
  let (obj,t) := r.heap.allocate (proto 0)
  let (fn,u) := t.allocate (proto RegExpIterator.functionPrototype)
  if resolve t setup then
    let last ← assign {r with heap := u} prototype (.object fn)
    return (.handler fn obj,i,last)
  else none

inductive Installed (p : Pattern) : Target → ObjectId → Realm → Prop where
  | ready {r : Realm} : Entered initial (source p) q i r →
      r.heap.allocate (proto 0) = (obj,t) → r.heap.node obj = none →
      Resolved t setup → t.allocate (proto RegExpIterator.functionPrototype) = (fn,u) →
      t.node fn = none → fn ≠ obj →
      Assigned {r with heap := u} prototype (.object fn) last →
      Installed p (.handler fn obj) i last

theorem installed (ok : install p = some (x,i,last)) : Installed p x i last := by
  obtain ⟨⟨q,j,r⟩,fresh,rest⟩ := Assign.bind_some_iff.mp ok
  let obj := (r.heap.allocate (proto 0)).1
  let t := (r.heap.allocate (proto 0)).2
  let f := proto RegExpIterator.functionPrototype
  have diff : (t.allocate f).1 ≠ obj := by
    intro eq
    have empty := t.allocate_fresh f
    rw [eq] at empty
    have no := empty.symm.trans (r.heap.node_allocate (proto 0))
    cases no
  dsimp only at rest
  split at rest
  next names =>
    obtain ⟨u,write,tail⟩ := Assign.bind_some_iff.mp rest
    cases tail
    exact .ready (RegExpModifier.entered fresh) rfl (r.heap.allocate_fresh (proto 0))
      (resolved names) rfl (t.allocate_fresh f) diff (assigned write)
  next => cases rest

def remove (p : Pattern) : Option (ObjectId × Realm) := do
  if resolve initial.heap setup then
    let (.normal true,h) ← Deletion.remove initial.heap prototype matchingKey | none
    let (_,i,r) ← createRx {initial with heap := h} (source p)
    if (RegExpRecompile.label "TypeError" RegExpSource.typeError).check r.heap then
      return (i,r)
    else none
  else none

def Removed (p : Pattern) (i : ObjectId) (r : Realm) :=
  Resolved initial.heap setup ∧
    ∃ h q, Deletion.Removed initial.heap prototype matchingKey (.normal true,h) ∧
      Entered {initial with heap := h} (source p) q i r ∧
      (RegExpRecompile.label "TypeError" RegExpSource.typeError).Read r.heap

theorem removed (ok : remove p = some (i,r)) : Removed p i r := by
  unfold remove at ok
  split at ok
  next names =>
    obtain ⟨_,erased,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next h =>
      obtain ⟨⟨q,j,u⟩,made,last⟩ := Assign.bind_some_iff.mp rest
      dsimp only at last
      split at last
      next known =>
        cases last
        exact ⟨resolved names,h,q,Deletion.remove_iff.mp erased,RegExpModifier.entered made,
          Lookup.read known⟩
      next => cases last
    next => cases rest
  next => cases ok

end JsProof.Test262.RegExpNewMatcher
