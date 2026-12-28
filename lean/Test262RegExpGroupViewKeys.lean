import Test262RegExpGroupViewArrays

/-! Specialize the ordinary enumeration theorem. Snapshot real
own-key order, probe each string descriptor, allocate Object.keys'
result and check it against the independently allocated operand.
Neither getters nor coercions can affect these key-only operations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroupView
open Objects
open Values (Datum Text)
open RegExpMatch (Resolved resolve resolved)
open StringScripts (World State)
open Enumerate (queries visible)

def listKeys (o : Object) := o.ownKeys.filterMap (visible o)

def keyTrace (o : Object) (g i : ObjectId) (u : World) : Enumerate.Trace State :=
  ⟨.normal i,u,.effect (.keys g (.normal o.ownKeys)) ::
      (queries o g o.ownKeys ++ [.array (listKeys o) i])⟩

def expectedKeys (names : List Text) := names.map Datum.text

def checkKeys (h : World) (receiver : ObjectId) (d : Bool) (names : List Text) : Option World := do
  if resolve h keysPath then
    let g ← ref h receiver d
    let o ← h.node g
    let (i,u) ← Enumerate.create factory h (listKeys o)
    checkArray u i (expectedKeys names)
  else none

structure CheckedKeys (h : World) (receiver : ObjectId) (d : Bool) (names : List Text) (t : World) : Prop where
  method : Resolved h keysPath
  result : ∃ g o i u, Reference h receiver d g ∧ h.node g = some o ∧ Enumerate.Created factory h (listKeys o) i u ∧
    (∀ call box, Enumerate.Enumerates (Enumerate.ordinary factory call box) h
      (.enumerable .keys) (.object g) (keyTrace o g i u)) ∧
    ComparedTo u i (expectedKeys names) t

theorem checkedKeys (ok : checkKeys h receiver d names = some t) : CheckedKeys h receiver d names t := by
  unfold checkKeys at ok
  split at ok
  next methods =>
    obtain ⟨g,group,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,node,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨i,u⟩,built,done⟩ := Assign.bind_some_iff.mp more
    refine ⟨resolved methods,g,o,i,u,reference group,node,Enumerate.created built,?_,compared done⟩
    intro call box
    apply Enumerate.run_iff.mp
    rw [Enumerate.keys node,Enumerate.observed]
    unfold listKeys at built
    rw [built]
    rfl
  next => cases ok

end JsProof.Test262.RegExpGroupView
