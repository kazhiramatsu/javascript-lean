import Test262StringFactoryBody
import ObjectStringFactory

/-! Hoisted function, optional prior object initializers, one assignment
through the prototype, instantiation and fall-through. A side table of
constructor code has a single entry at the declared function identity.
Both property accesses resolve the current binding to that identity. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringFactory
open Objects
open Strings.Factory (declare enter Entered read Read)
open StringScripts (World getter)
open StringCalls (remember)
open Values (Datum)
open PrimitiveHome (key)

def keys : Strings.Factory.Keys := ⟨key "prototype",key "constructor"⟩

structure Build where
  functionName : String
  instanceName : String
  declarations : List StringCoercion.Decl
  transfer : Assignment
  argument : Datum
  body : List Assignment
  deriving Lean.ToExpr

def declareIn (b : Build) (h : World) : ObjectId × World :=
  let (fn,_,t) := declare keys 0 h
  (fn,remember b.functionName (.object fn) (remember b.instanceName .undef t))

def Declared (b : Build) (h : World) (fn : ObjectId) (w : World) :=
  ∃ p t, declare keys 0 h = (fn,p,t) ∧ h.node fn = none ∧ fn ≠ p ∧
    Read getter keys t fn p t ∧ Get getter t p keys.constructor (.object p) 3
      (.normal (.object fn),t) ∧
    w = remember b.functionName (.object fn) (remember b.instanceName .undef t)

theorem declared (ok : declareIn b h = (fn,w)) : Declared b h fn w := by
  unfold declareIn at ok
  cases eq : declare keys 0 h with
  | mk i pair =>
    obtain ⟨p,t⟩ := pair
    rw [eq] at ok
    cases ok
    have linked := Strings.Factory.linked eq
    exact ⟨p,t,eq,linked.1,linked.2.1,Strings.Factory.initial eq _,
      Strings.Factory.back_reference eq _,rfl⟩

def setup (b : Build) (h : World) : Option Frame := do
  let (fn,w) := declareIn b h
  let ready ← StringCoercion.setup ⟨w,[]⟩ b.declarations
  if ready.heap.extra.read b.functionName = some (.object fn) then
    let (parent,x) ← read getter keys ready.heap fn
    let loan ← apply parent .undef ⟨⟨x,ready.methods⟩,[]⟩ [b.transfer]
    if loan.scope.heap.extra.read b.functionName = some (.object fn) then
      let (i,y) ← enter getter keys loan.scope.heap fn
      let done ← apply i b.argument (loan.next y) b.body
      return done.next (remember b.instanceName (.object i) done.scope.heap)
    else none
  else none

def Prepared (b : Build) (h : World) (f : Frame) :=
  ∃ fn w ready parent x loan i y done, Declared b h fn w ∧
    StringCoercion.Prepared ⟨w,[]⟩ b.declarations ready ∧
    ready.heap.extra.read b.functionName = some (.object fn) ∧
    Read getter keys ready.heap fn parent x ∧
    Applied parent .undef ⟨⟨x,ready.methods⟩,[]⟩ [b.transfer] loan ∧
    loan.scope.heap.extra.read b.functionName = some (.object fn) ∧
    Entered getter keys loan.scope.heap fn i y ∧
    Applied i b.argument (loan.next y) b.body done ∧
    f = done.next (remember b.instanceName (.object i) done.scope.heap) ∧
    f.scope.heap.extra.read b.instanceName = some (.object i)

theorem prepared (ok : setup b h = some f) : Prepared b h f := by
  obtain ⟨ready,ds,r⟩ := Assign.bind_some_iff.mp ok
  split at r
  next first =>
    obtain ⟨⟨parent,x⟩,proto,rest⟩ := Assign.bind_some_iff.mp r
    obtain ⟨loan,write,tail⟩ := Assign.bind_some_iff.mp rest
    split at tail
    next second =>
      obtain ⟨⟨i,y⟩,made,body⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨done,ran,eq⟩ := Assign.bind_some_iff.mp body
      cases eq
      exact ⟨_,_,ready,parent,x,loan,i,y,done,declared rfl,StringCoercion.prepared ds,first,
        Strings.Factory.read_iff.mp proto,applied write,second,Strings.Factory.enter_iff.mp made,
        applied ran,rfl,StringCast.read_back ⟨done.scope.heap,[]⟩ _ _⟩
    next => cases tail
  next => cases r

end JsProof.Test262.StringFactory
