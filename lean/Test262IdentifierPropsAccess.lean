import Test262IdentifierPropsBuild
import Test262LanguageWordsCells

/-!
Inherited hasOwnProperty, the current property read, and, only for
accessors, a setter call and an independent observation of the global.
The trace records receiver and complete argument lists for both calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierProps
open JsProof.Values (Text)
open JsProof.Objects
open Directive (key number)

structure Event where
  name : Text
  thisValue : V
  arguments : List V

structure Memory where
  test : V := .undef
  calls : List Event := []
  unsupported : Bool := false

def recorded (m : Memory) (x : Text) (self : V) (args : List V) : Memory :=
  {m with calls := m.calls ++ [⟨x,self,args⟩]}

def dispatch (l : Layout) : Calls Memory := fun id self args h =>
  match l.resolve id with
  | some (.read x) => (.normal (literal x),{h with extra := recorded h.extra x self args})
  | some (.write x) =>
    let t := recorded h.extra x self args
    (.normal .undef,{h with extra := {t with test := literal x}})
  | none => (.normal .undef,{h with extra := {h.extra with unsupported := true}})

def zero := number 0

def readAt (m : Memory) (x : Text) := recorded m x receiver []

def writeAt (m : Memory) (x : Text) : Memory :=
  {recorded (readAt m x) x receiver [zero] with test := literal x}

def global (m : Memory) := LanguageWords.installed (key "test") m.test

theorem global_set (mode : Bool) (m : Memory) (x : Text) :
    (global (readAt m x)).assign (.script mode) (key "test") (literal x) =
      some (global (writeAt m x)) ∧
    (global (writeAt m x)).read (.script mode) (key "test") = some (literal x) :=
  ⟨LanguageWords.reassigned ..,LanguageWords.read ..⟩

theorem getter {l : Layout} {i : Nat} {x : Text} (m : Memory)
    (hit : l.target.own (.string x) = some (pair i))
    (body : l.resolve (i+1) = some (.read x)) :
    Objects.Get (dispatch l) (heap l.target m) 0 (.string x) receiver 1
      (.normal (literal x),heap l.target (readAt m x)) := by
  have run : dispatch l (i+1) receiver [] (heap l.target m) =
      (.normal (literal x),heap l.target (readAt m x)) := by
    rw [dispatch,body];rfl
  rw [← run]
  exact ⟨_,.own rfl hit,.getter⟩

theorem setter_call {l : Layout} {i : Nat} {x : Text} (m : Memory)
    (hit : l.target.own (.string x) = some (pair i))
    (body : l.resolve i = some (.write x)) :
    Objects.Set (dispatch l) (heap l.target (readAt m x)) 0 (.string x) zero receiver 1
      (.normal true,heap l.target (writeAt m x)) := by
  have run : Outcome.map (fun _ => true)
      (dispatch l i receiver [zero] (heap l.target (readAt m x))) =
      (.normal true,heap l.target (writeAt m x)) := by
    rw [dispatch,body];rfl
  rw [← run]
  exact ⟨_,.own rfl hit,.setter⟩

def hasOwn (l : Layout) (x : Text) := (l.target.own (.string x)).isSome

theorem own_check {l : Layout} {f : Form} {x : Text}
    (ordinary : Ordinary l) (slot : Slot l f x) (m : Memory) :
    Objects.Get (dispatch l) (heap l.target m) 0 ownName receiver 2
      (.normal (.object 2),heap l.target m) ∧ hasOwn l x = true := by
  refine ⟨⟨_,.parent rfl ordinary.2.2.1 ordinary.2.1
    (.own (o:=proto) (d:=.data (.object 2) true false true) rfl rfl),.data⟩,?_⟩
  rw [Slot] at slot
  rw [hasOwn]
  split at slot
  · obtain ⟨_,_,own,_⟩ := slot;rw [own];rfl
  · rw [slot];rfl

def visit (f : Form) (m : Memory) (x : Text) : Memory :=
  if f.pair then writeAt m x else m

def Checked (l : Layout) (f : Form) (x : Text) (m t : Memory) :=
  Objects.Get (dispatch l) (heap l.target m) 0 ownName receiver 2
    (.normal (.object 2),heap l.target m) ∧ hasOwn l x = true ∧
  if f.pair then
    Objects.Get (dispatch l) (heap l.target m) 0 (.string x) receiver 1
      (.normal (literal x),heap l.target (readAt m x)) ∧
    Objects.Set (dispatch l) (heap l.target (readAt m x)) 0 (.string x) zero receiver 1
      (.normal true,heap l.target t) ∧
    t.test = literal x ∧
    t.calls = m.calls ++ [⟨x,receiver,[]⟩,⟨x,receiver,[zero]⟩]
  else
    Objects.Get (dispatch l) (heap l.target m) 0 (.string x) receiver 1
      (.normal (literal x),heap l.target t) ∧ t = m

theorem checked {l : Layout} {f : Form} {x : Text}
    (ordinary : Ordinary l) (slot : Slot l f x) (m : Memory) :
    Checked l f x m (visit f m x) := by
  obtain ⟨inherited,answer⟩ := own_check ordinary slot m
  refine ⟨inherited,answer,?_⟩
  rw [Slot] at slot
  rw [visit]
  cases kind : f.pair with
  | false =>
    rw [kind] at slot
    exact ⟨⟨_,.own rfl slot,.data⟩,rfl⟩
  | true =>
    rw [kind] at slot
    obtain ⟨i,_,hit,write,read⟩ := slot
    refine ⟨getter m hit read,setter_call m hit write,rfl,?_⟩
    change (m.calls ++ [_]) ++ [_] = _
    rw [List.append_assoc];rfl

end JsProof.Test262.IdentifierProps
