import Test262RegExpSplitDynamic
import Test262RegExpSplitClamp
import Test262RegExpLiveCursor
import Test262RegExpReplaceCompileProtocol
import Test262RegExpExecArguments
import Test262RegExpSplitDeleted

/-! §7.3.22. The first getter creates the holder of the computed
species property. The second creates an ordinary constructible
function. Both calls use the object whose getter was read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitOvershoot
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpSplitRealm (initial loan)
open StringMatchIterator (species ctor)
open RegExpExec (execKey)
open RegExpExecArguments (read Saw saw)
open SpeciesConstructor (ctorKey)
open RegExpMatchReject (speciesKey)

structure Accessor where
  id : ObjectId
  fn : ObjectId

def Accessor.descriptor (a : Accessor) : Descriptor :=
  .accessor (some a.fn) none true true

def object (h : World) (k : Key) : Accessor × World :=
  let (i,t) := h.allocate (proto 0)
  let (f,u) := t.allocate fnObject
  let a : Accessor := ⟨i,f⟩
  (a,u.setNode i ((proto 0).put k a.descriptor))

structure Chain where
  base : Accessor
  holder : Accessor
  fn : ObjectId

def getter (x : Chain) : Calls State := fun f self args h =>
  if f = x.base.fn ∧ self = .object x.base.id ∧ args = [] then
    let (a,t) := object h species
    if resolve (h.allocate (proto 0)).2 speciesKey then (.normal (.object a.id),t)
    else (.typeError,h)
  else if f = x.holder.fn ∧ self = .object x.holder.id ∧ args = [] then
    let (c,t) := RegExpSplitRealm.holder h
    (.normal (.object c),t)
  else StringMatchIterator.native {} f self args h

def selection (x : Chain) : SpeciesConstructor.Ops State :=
  ⟨ctor,Symbols.Constant.species.id,getter x,3,fun _ i => decide (i = x.fn)⟩

def choose (a : Accessor) (h : World) : Option (Chain × World) :=
  let (b,u) := object h species
  let (c,t) := RegExpSplitRealm.holder u
  if search h a.id ctorKey 3 = some (some ⟨a.id,a.descriptor⟩) ∧
      resolve (h.allocate (proto 0)).2 speciesKey = true ∧
      search u b.id species 3 = some (some ⟨b.id,b.descriptor⟩) ∧ b.fn ≠ a.fn
    then some (⟨a,b,c⟩,t) else none

structure Chosen (a : Accessor) (h : World) (x : Chain) (t : World) : Prop where
  base : x.base = a
  symbol : Resolved (h.allocate (proto 0)).2 speciesKey
  order : ∃ u, object h species = (x.holder,u) ∧ h.node x.holder.id = none ∧
    RegExpSplitRealm.holder u = (x.fn,t) ∧ u.node x.fn = none ∧
    Get (getter x) h a.id ctorKey (.object a.id) 3 (.normal (.object x.holder.id),u) ∧
    Get (getter x) u x.holder.id species (.object x.holder.id) 3 (.normal (.object x.fn),t)
  selected : SpeciesConstructor.Selected (selection x) h a.id (.normal x.fn,t)

theorem chosen (ok : choose a h = some (x,t)) : Chosen a h x t := by
  let b := (object h species).1
  let u := (object h species).2
  let c := (RegExpSplitRealm.holder u).1
  let v := (RegExpSplitRealm.holder u).2
  let y : Chain := ⟨a,b,c⟩
  unfold choose at ok
  dsimp only at ok
  split at ok
  next valid =>
    cases ok
    obtain ⟨first,name,second,ne⟩ := valid
    have read : Get (getter y) h a.id ctorKey (.object a.id) 3 (.normal (.object b.id),u) := by
      refine ⟨_,search_iff.mpr first,Objects.read_iff.mpr ?_⟩
      change getter y a.fn (.object a.id) [] h = _
      rw [getter,ite_eq_left ⟨rfl,rfl,rfl⟩]
      exact ite_eq_left name
    have found : Get (getter y) u b.id species (.object b.id) 3 (.normal (.object c),v) := by
      refine ⟨_,search_iff.mpr second,Objects.read_iff.mpr ?_⟩
      change getter y b.fn (.object b.id) [] u = _
      rw [getter,ite_eq_right (fun hit => ne hit.1),ite_eq_left ⟨rfl,rfl,rfl⟩]
    refine ⟨rfl,resolved name,⟨u,rfl,h.allocate_fresh (proto 0),rfl,u.allocate_fresh fnObject,
      read,found⟩,.normal read (.property (.normal found ?_))⟩
    change SpeciesConstructor.finish (selection y) (.object c) v = _
    have yes : (selection y).constructible v c = true := decide_eq_true rfl
    rw [SpeciesConstructor.finish,ite_eq_left yes]
  next => cases ok

end JsProof.Test262.RegExpSplitOvershoot
