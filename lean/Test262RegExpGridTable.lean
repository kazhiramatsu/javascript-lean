import Test262RegExpGridCall
import Test262RegExpFactoryStep
import Test262RegExpGroupViewArrays

/-! Array literal with pairs. Allocate the outer array first, then
create each inner array and install its identity in the outer object
before evaluating the next element. All four Script var declarations
are hoisted ahead of any earlier method calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGrid
open Objects
open Values (Text)
open StringScripts (World getter)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpFactory (number emptyArray)
open RegExpTemplate (text)

structure Names where
  table : String
  counter : String
  first : String
  second : String
  deriving Lean.ToExpr

def Names.all (n : Names) := [n.table,n.counter,n.first,n.second]

abbrev Pair := Text × Text

structure Program where
  names : Names
  introCalls : List Call
  pairs : List Pair
  body : List Call
  deriving Lean.ToExpr

def hoist : World → List String → Option World
  | h,[] => some h
  | h,k :: ks => do hoist (← GlobalVar.introduce globalId h (key k)) ks

inductive Hoisted : World → List String → World → Prop where
  | done : Hoisted h [] h
  | next : (∀ strict, GlobalVar.Introduced globalId strict h (key k) u) →
      Hoisted u ks t → Hoisted h (k::ks) t

theorem hoisted (ok : hoist h ks = some t) : Hoisted h ks t := by
  induction ks generalizing h with
  | nil => cases ok;exact .done
  | cons k ks ih =>
    obtain ⟨u,decl,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (GlobalVar.introduced decl) (ih tail)

def cells (p : Pair) := [text p.1,text p.2]

def fill (a : ObjectId) : World → Nat → List Pair → Option World
  | h,_,[] => some h
  | h,i,p :: ps => do
    let (b,u) ← Enumerate.create RegExpGroupView.factory h (cells p)
    let w ← Arrays.insertAtEnd u a i (.object b)
    fill a w (i+1) ps

inductive Filled (a : ObjectId) : World → Nat → List Pair → World → Prop where
  | done : Filled a h i [] h
  | next : Enumerate.Created RegExpGroupView.factory h (cells p) b u →
      Arrays.Inserted u a i (.object b) w →
      Filled a w (i+1) ps t → Filled a h i (p::ps) t

theorem filled (ok : fill a h i ps = some t) : Filled a h i ps t := by
  induction ps generalizing h i with
  | nil => cases ok;exact .done
  | cons p ps ih =>
    rw [fill] at ok
    obtain ⟨⟨b,u⟩,built,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨w,set,last⟩ := Assign.bind_some_iff.mp tail
    exact .next (Enumerate.created built) (Arrays.inserted set) (ih last)

def beginLoop (p : Program) (h : World) : Option (ObjectId × World) := do
  let (a,u) := h.allocate emptyArray
  let v ← fill a u 0 p.pairs
  let w ← GlobalVar.place globalId v (key p.names.table) (.object a)
  let t ← GlobalVar.place globalId w (key p.names.counter) (number 0)
  return (a,t)

def Began (p : Program) (h : World) (a : ObjectId) (t : World) :=
  ∃ u v w, h.allocate emptyArray = (a,u) ∧ h.node a = none ∧
    u.node a = some emptyArray ∧ Filled a u 0 p.pairs v ∧
    (∀ strict, GlobalVar.Placed globalId getter strict v (key p.names.table) (.object a) w) ∧
    (∀ strict, GlobalVar.Placed globalId getter strict w (key p.names.counter) (number 0) t)

theorem began (ok : beginLoop p h = some (a,t)) : Began p h a t := by
  obtain ⟨v,built,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,table,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,counter,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,v,w,rfl,h.allocate_fresh emptyArray,h.node_allocate emptyArray,
    filled built,GlobalVar.placed getter table,GlobalVar.placed getter counter⟩

end JsProof.Test262.RegExpGrid
