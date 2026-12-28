import Test262TypedCallback
import ObjectTypedSpecies

/-!
A projection onto the keys constructor and @@species. The concrete
typed receiver is local object 0. Objects 1 and 2 are its concrete
prototype and intrinsic constructor, 3 is the species holder, 4 and
5 are the counter and abrupt getters. Objects 6–8 stand for Array, an
empty function and a function returning a fresh zero-length view.
Getters retain the receiver and argument list in issue order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)

def symbol : Key := .symbol 2
def resultId : Nat := 10
def sourceBuffer : Nat := 11
def customId : Nat := 12
def outputBuffer : Nat := 13
def error : V := .object 9

structure InvocationRecord where
  id : Nat
  receiver : V
  args : List V
  deriving Repr, Lean.ToExpr

inductive Product where
  | none | ordinary | empty | resized
  deriving Repr, Lean.ToExpr

structure State where
  calls : List InvocationRecord := []
  counter : Nat := 0
  made : Product := .none
  deriving Repr, Lean.ToExpr

abbrev Memory := Heap State
def concrete : Object :=
  {properties := [(ctorKey,.data (.object 2) true false true)]}

def initial : Memory :=
  ⟨[{prototype:=some 1},concrete,{prototype:=some 14},{},{},{},{},{},{},{},
     {prototype:=some 1},{},{},{},{properties:=[(symbol,.accessor (some 15) none false true)]},{},{}],{}⟩

def call : Calls State := fun id self args h =>
  let s := {h.extra with calls:=h.extra.calls ++ [⟨id,self,args⟩]}
  match id with
  | 4 => (.normal .undef,{h with extra:={s with counter:=s.counter+1}})
  | 5 => (.throwValue error,{h with extra:=s})
  | 15 => (.normal self,{h with extra:=s})
  | _ => (.typeError,{h with extra:=s})

def selection : SpeciesConstructor.Ops State :=
  ⟨2,2,call,4,fun _ i => decide (i = 2 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = customId)⟩

theorem ordinary : TypedArrayIndex.Classified ctorKey .ordinary ∧
    TypedArrayIndex.Classified symbol .ordinary :=
  ⟨TypedArrayIndex.classified_iff.mp rfl,TypedArrayIndex.classified_iff.mp rfl⟩

theorem keys : TypedArrayProperties.propertyKey (.named "constructor") = ctorKey ∧
    TypedArrayProperties.propertyKey .species = symbol := ⟨rfl,rfl⟩

theorem dispatch (h : Memory) (id : Nat) (receiver args) :
    (call id receiver args h).2.extra.calls = h.extra.calls ++ [⟨id,receiver,args⟩] ∧
    (call id receiver args h).2.nodes = h.nodes := by
  simp only [call]
  split <;> exact ⟨rfl,rfl⟩

theorem default : Selected selection initial 0 (.normal 2,(call 15 (.object 2) [] initial).2) :=
  SpeciesConstructor.run_iff.mp rfl

inductive Site where
  | own | inherited | species
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.key : Site → Key
  | .species => symbol
  | _ => ctorKey

def locate (h : Memory) : Site → Option (Nat × Memory)
  | .own => some (0,h)
  | .inherited => some (1,h)
  | .species => do
    let (.normal (.object 3),t) ← get call h 0 ctorKey (.object 0) 4 | none
    return (3,t)

inductive Located (h : Memory) : Site → Nat → Memory → Prop where
  | own : Located h .own 0 h
  | inherited : Located h .inherited 1 h
  | species : Get call h 0 ctorKey (.object 0) 4 (.normal (.object 3),t) →
      Located h .species 3 t

theorem located {h t : Memory} {where_ : Site}
    (ok : locate h where_ = some (i,t)) : Located h where_ i t := by
  cases where_ with
  | own => cases ok;exact .own
  | inherited => cases ok;exact .inherited
  | species =>
    obtain ⟨⟨answer,m⟩,found,tail⟩ := unpack ok
    cases answer with
    | normal v =>
      cases v with
      | object id =>
        match id with
        | 0 | 1 | 2 | _+4 => cases tail
        | 3 => cases tail;exact .species (get_iff.mpr found)
      | _ => cases tail
    | _ => cases tail
end JsProof.Test262.TypedSpecies
