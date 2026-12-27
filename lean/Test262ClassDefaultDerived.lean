import Test262ClassDefaultBase

/-!
Explicit super receives a fresh derived-this slot. The default
constructor forwards its incoming list directly. The two rules share a
heap and constructor callbacks, preserving newTarget through nesting.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

def Forward.project (args : List V) : Forward → Option (List V)
  | .default => some args
  | .first => some [argument args]
  | .literal vs => some vs
  | .sum => do
    let .normal result ← Compound.compute .add (argument args) (argument args.tail) | none
    return [result]

def parent (child : ObjectId) (h : World) : SuperCall.Reply World Unit ObjectId :=
  match h.node child with
  | some {prototype := some fn,..} => (.ok fn,h)
  | _ => (.error (),h)

def construct (call : Build) (h : World) (_ : ObjectId) (args : List V) (target : ObjectId) :
    SuperCall.Reply World Unit ObjectId :=
  match call h args target with
  | some (id,t) => (.ok id,t)
  | none => (.error (),h)

def automatic (child original : ObjectId) (call : Build) :
    DefaultDerived.Methods World Unit ObjectId (List V) ObjectId where
  parent := parent child
  constructor fn := decide (fn = original)
  typeError := ()
  construct := construct call
  elements h _ := (.ok (),h)

structure Frame where
  heap : World
  bound : Option ObjectId := none

def explicit (child original : ObjectId) (call : Build) (mode : Forward) (args : List V) :
    SuperCall.Ops Frame Unit ObjectId (List V) ObjectId where
  lookup s := ((parent child s.heap).1,s)
  arguments s :=
    match mode.project args with
    | none => (.error (),s)
    | some vs => (.ok vs,s)
  constructor fn := decide (fn = original)
  typeError := ()
  construct s fn vs target :=
    let (out,t) := construct call s.heap fn vs target
    (out,{s with heap := t})
  bindThis s self :=
    if s.bound.isSome then (.error (),s)
    else (.ok (),{s with bound := some self})
  elements s _ := (.ok (),s)

def defaultBuild (child original : ObjectId) (call : Build) : Build := fun h args target =>
  match DefaultDerived.run (automatic child original call) args target h with
  | (.normal self,w) => some (self,w)
  | _ => none

def explicitBuild (child original : ObjectId) (call : Build) (mode : Forward) : Build :=
  fun h args target => do
    let (.normal self,w) := SuperCall.run (explicit child original call mode args) target
      {heap := h} | none
    let some id := w.bound | none
    guard (decide (id = self))
    return (id,w.heap)

def derived (child original : ObjectId) (call : Build) (mode : Forward) : Build :=
  match mode with
  | .default => defaultBuild child original call
  | _ => explicitBuild child original call mode

def Delivered (child original : ObjectId) (call : Build) (mode : Forward) (h : World)
    (args : List V) (target self : ObjectId) (w : World) :=
  parent child h = (.ok original,h) ∧
    ∃ vs, mode.project args = some vs ∧ call h vs target = some (self,w)

variable {child original target self : ObjectId} {call : Build} {mode : Forward}
  {h t w : World} {args vs : List V}

theorem same_heap {fn : ObjectId} (ok : (parent child h).1 = .ok fn) :
    parent child h = (.ok fn,h) := by
  unfold parent at *
  cases node : h.node child with
  | none => rw [node] at ok; cases ok
  | some o =>
    rw [node] at ok
    cases o with
    | mk proto e ps =>
      cases proto <;> cases ok
      rfl

theorem constructed_iff :
    construct call h original args target = (.ok self,w) ↔ call h args target = some (self,w) := by
  unfold construct
  cases call h args target with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some pair =>
    cases pair
    exact ⟨fun eq => (by cases eq; rfl),fun eq => by cases eq; rfl⟩

theorem default_iff :
    defaultBuild child original call h args target = some (self,w) ↔
      Delivered child original call .default h args target self w := by
  constructor
  · intro ok
    unfold defaultBuild at ok
    cases run : DefaultDerived.run (automatic child original call) args target h with
    | mk tag t =>
      rw [run] at ok
      cases tag <;> cases ok
      obtain ⟨fn,t,u,found,gate,invoked,done⟩ := DefaultDerived.returned_iff.mp run
      dsimp only [automatic] at found gate invoked done
      cases done
      have same := same_heap (child := child) (h := h) (fn := fn) (by rw [found])
      cases Prod.mk.inj (found.symm.trans same) |>.2
      cases of_decide_eq_true gate
      exact ⟨same,args,rfl,constructed_iff.mp invoked⟩
  · rintro ⟨found,vs,argsOk,run⟩
    cases argsOk
    have step : DefaultDerived.Returned (automatic child original call) args target h self w :=
      ⟨original,h,w,found,decide_eq_true (Eq.refl original),(constructed_iff (original := original)).mpr run,rfl⟩
    rw [defaultBuild,DefaultDerived.returned_iff.mpr step]
end JsProof.Test262.ClassDefault
