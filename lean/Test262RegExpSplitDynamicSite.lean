import Test262RegExpSplitBindings
import Test262RegExpSplitSite

/-! A species function either returns a newly evaluated object literal
or a captured object by reference. The latter is looked up again for
each constructor call. The explicit return replaces the fresh this. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Objects
open StringScripts (World State)
open RegExpMatch (Callback Construct custom Custom custom_iff Resolved)
open RegExpSplitSite (onHolder install installed)
open RegExpClosures (localVar)

inductive Target where
  | fresh (b : Machine)
  | held (name : String)
  deriving Lean.ToExpr

structure Factory where
  b : Machine
  held : Option (String × ObjectId)

def choose (x : Frame) : Target → Option Factory
  | .fresh b => some ⟨b,none⟩
  | .held name => do
    let (ref,i,b) ← x.saved
    if name = ref then return ⟨b,some (name,i)⟩ else none

def serve (f : Factory) (h : World) : Option (ObjectId × World) :=
  match f.held with
  | none => make f.b h
  | some (ref,i) =>
    if localVar h ref = some (.object i) then some (i,h) else none

inductive Served (f : Factory) (h : World) : ObjectId → World → Prop where
  | fresh : f.held = none → Made f.b h i t → Served f h i t
  | shared : f.held = some (name,i) → localVar h name = some (.object i) → Served f h i h

theorem served (ok : serve f h = some (i,t)) : Served f h i t := by
  rw [serve] at ok
  split at ok
  next absent => exact .fresh absent (made ok)
  next ref j held =>
    split at ok
    next found => cases ok;exact .shared held found
    next => cases ok

def provide : Callback Factory := fun f h _ _ => do
  let (i,t) ← serve f h
  return (.normal ⟨i,none,none⟩,t)

theorem provided (ok : provide f h self args = some out) :
    ∃ i t, Served f h i t ∧ out = (.normal ⟨i,none,none⟩,t) := by
  obtain ⟨⟨i,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨i,t,served made,rfl⟩

structure Site where
  i : ObjectId
  fn : ObjectId
  factory : Factory

def setup (x : Frame) (base : String) (target : Target) : Option (Site × World) := do
  let f ← choose x target
  let .object i ← localVar x.heap base | none
  let obj ← x.heap.node i
  let some (.data (.object owner) _ _ _) := obj.own SpeciesConstructor.ctorKey | none
  let (fn,t) ← install i owner x.heap
  return (⟨i,fn,f⟩,t)

def Ready (x : Frame) (base : String) (target : Target) (s : Site) (t : World) :=
  choose x target = some s.factory ∧ localVar x.heap base = some (.object s.i) ∧
  ∃ owner u, Resolved x.heap (onHolder s.i owner false).path ∧
    RegExpMatch.closure x.heap = (s.fn,u) ∧
    Objects.Set StringScripts.getter u owner StringMatchIterator.species (.object s.fn) (.object owner) 3
      (.normal true,t)

theorem ready {base : String} (ok : setup x base target = some (s,t)) : Ready x base target s t := by
  obtain ⟨f,selected,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,found,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    obtain ⟨obj,node,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next =>
      obtain ⟨⟨fn,u⟩,made,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      obtain ⟨path,w,created,set⟩ := installed made
      exact ⟨selected,found,_,w,path,created,set⟩
    next => cases rest
  next => cases rest

def Site.construct (s : Site) : Construct := fun h c i flags =>
  if c = s.fn then custom s.fn s.factory provide h i flags else none

theorem constructed {s : Site} :
    s.construct h c i flags = some out ↔
      c = s.fn ∧ Custom s.fn s.factory provide h i flags out := by
  rw [Site.construct]
  split
  next eq => rw [and_iff_right eq,custom_iff]
  next no =>
    constructor
    · intro bad;cases bad
    · intro bad;exact False.elim (no bad.1)

def Site.ops (s : Site) : RegExpSplit.Ops State :=
  ⟨RegExpMatch.operations {} (some s.fn) s.construct,
   fun m => s.factory.b.ops m.id,1,RegExpParts.budget,512⟩

end JsProof.Test262.RegExpSplitDynamic
