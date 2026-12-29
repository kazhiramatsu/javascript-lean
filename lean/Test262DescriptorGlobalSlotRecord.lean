import Test262DescriptorIntrinsicSlot
import ObjectGlobalBindingRules

/-! Script this refers to the global object in both modes. Global
var declarations and assignments touch the own properties of that
same object. The variable and descriptor reads check identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorGlobalSlot
open Objects
open Values (Text)
open DescriptorScripts (Store V fresh normalObject)
open Objects.Assign (bind_some_iff)
open Assignments (ascii)

def global : ObjectId := fresh.nodes.length
def initial : Store := (fresh.allocate normalObject).2
def selfValue (strict : Bool) := (TopLevel.Goal.script strict).thisValue global

theorem self_identity (strict : Bool) : selfValue strict = .object global := rfl

def env (h : Store) : Option TopLevel.Env := do
  return {target := ← h.node global}

def declare (strict : Bool) (h : Store) (x : String) : Option Store := do
  let t ← (← env h).declare (.script strict) (.string (ascii x)) .variable
  return h.setNode global t.target

def write (strict : Bool) (h : Store) (x : String) (v : V) : Option Store := do
  let t ← (← env h).assign (.script strict) (.string (ascii x)) v
  return h.setNode global t.target

def read (strict : Bool) (h : Store) (x : String) : Option V := do
  (← env h).read (.script strict) (.string (ascii x))

def prepare (strict : Bool) (x y : String) : Option Store := do
  let h ← declare strict initial x
  let h ← declare strict h y
  let (i,h) := h.allocate normalObject
  write strict h x (.object i)

def entry (strict : Bool) :=
  normalObject.put Objects.Properties.Field.value.key (.fresh (selfValue strict))

def install (strict : Bool) (x y : String) (k : Text) : Option Store := do
  let h ← prepare strict x y
  let target ← read strict h x
  let (i,t) := h.allocate (entry strict)
  let (.normal _,u) ← DescriptorScripts.defineSingle t false target
    (.primitive (.text k)) (.object i) | none
  let current ← read strict u x
  let (.normal (.object d),w) ← DescriptorScripts.snapshot u current (.primitive (.text k)) | none
  write strict w y (.object d)

def Installed (strict : Bool) (x y : String) (k : Text) (t : Store) :=
  ∃ h target i a result u v d w,
    prepare strict x y = some h ∧ read strict h x = some target ∧
    h.allocate (entry strict) = (i,a) ∧
    DescriptorScripts.defineSingle a false target (.primitive (.text k)) (.object i) =
      some (.normal result,u) ∧ read strict u x = some v ∧
    DescriptorScripts.snapshot u v (.primitive (.text k)) = some (.normal (.object d),w) ∧
    write strict w y (.object d) = some t

theorem installed {strict x y k t} (ok : install strict x y k = some t) :
    Installed strict x y k t := by
  unfold install at ok
  obtain ⟨h,init,ok⟩ := bind_some_iff.mp ok
  obtain ⟨target,found,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨result,u⟩,defined,ok⟩ := bind_some_iff.mp ok
  cases result with
  | normal r =>
    obtain ⟨v,current,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨answer,w⟩,reflected,ok⟩ := bind_some_iff.mp ok
    cases answer with
    | normal val =>
      cases val with
      | object d => exact ⟨h,target,_,_,r,u,v,d,w,init,found,rfl,defined,current,reflected,ok⟩
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

def observe (strict : Bool) (h : Store) (x : String) (k : Key) : Option Store := do
  let .object i ← read strict h x | none
  let (.normal v,t) ← get DescriptorScripts.invoke h i k (.object i) h.nodes.length | none
  guard (decide (v = selfValue strict))
  return t

def Observed (strict : Bool) (h : Store) (x : String) (k : Key) (t : Store) :=
  ∃ i, read strict h x = some (.object i) ∧
    Get DescriptorScripts.invoke h i k (.object i) h.nodes.length (.normal (.object global),t)

theorem observed {strict h x k t} (ok : observe strict h x k = some t) :
    Observed strict h x k t := by
  unfold observe at ok
  obtain ⟨v,got,ok⟩ := bind_some_iff.mp ok
  cases v with
  | object i =>
    obtain ⟨⟨answer,u⟩,called,ok⟩ := bind_some_iff.mp ok
    cases answer with
    | normal result =>
      obtain ⟨same,last⟩ := DescriptorScripts.guard_then.mp ok
      rw [of_decide_eq_true same,self_identity] at called
      cases last
      exact ⟨i,got,get_iff.mpr called⟩
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.DescriptorGlobalSlot
