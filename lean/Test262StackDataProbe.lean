import Test262StackDataEnumerate

/-!
propertyHelper.js for a string-valued non-index key on an ordinary object. Perform the distinct trial, restore writable values, then test configurability by deletion. Read-only and non-configurable paths check their negative observations too.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackData
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)

open StackGuard (Hooks distinct_home)
open ErrorCause (trial distinct)

def slot (o : Object) (v : V) (w e c : Bool) := o.put key (.data v w e c)

def restored (o : Object) (v : V) (w e c : Bool) : Object :=
  if w then slot (slot o (trial v) true e c) v true e c else o

def cleaned (o : Object) (v : V) (w e c : Bool) :=
  let p := restored o v w e c
  if c then p.erase key else p

inductive Wrote (h : Store) (i : ObjectId) (v : V) : Bool → Store → Prop where
  | no : Set unused h i key (trial v) (.object i) 1 (.normal false,h) →
      Get unused h i key (.object i) 1 (.normal v,h) → Wrote h i v false h
  | yes : Set unused h i key (trial v) (.object i) 1 (.normal true,q) →
      Get unused q i key (.object i) 1 (.normal (trial v),q) →
      Set unused q i key v (.object i) 1 (.normal true,u) →
      Get unused u i key (.object i) 1 (.normal v,u) → Wrote h i v true u

inductive Deleted (h : Store) (i : ObjectId) : Bool → Store → Prop where
  | no : Deletion.Removed h i key (.normal false,h) →
      (∃ o d, h.node i = some o ∧ o.own key = some d) → Deleted h i false h
  | yes : Deletion.Removed h i key (.normal true,t) →
      (∃ o, t.node i = some o ∧ o.own key = none) → Deleted h i true t

structure Check (h : Store) (i : ObjectId) (v : V) (w e c : Bool) (t : Store) : Prop where
  descriptor : ∃ o, h.node i = some o ∧ o.own key = some (.data v w e c)
  value : ∀ call, Get call h i key (.object i) 1 (.normal v,h)
  enumeration : Enumerated h i e
  distinct : trial v ≠ v
  effects : ∃ u, Wrote h i v w u ∧ Deleted u i c t

theorem overwrite (h : Store) (i : ObjectId) (o q : Object) :
    (h.setNode i o).setNode i q = h.setNode i q := by
  unfold Heap.setNode
  dsimp only
  rw [List.set_set]

theorem original {h : Store} (node : h.node i = some o) : h.setNode i o = h := by
  obtain ⟨xs,extra⟩ := h
  suffices xs.set i o = xs by rw [Heap.setNode,this]
  induction xs generalizing i with
  | nil => cases i <;> cases node
  | cons x xs ih =>
    cases i with
    | zero => cases node; rfl
    | succ i =>
      change x::(xs.set i o) = x::xs
      rw [ih (i:=i) node]

theorem probeWrite {h : Store} (node : h.node i = some o)
    (hit : o.own key = some (.data v w e c)) :
    Wrote h i v w (h.setNode i (restored o v w e c)) ∧
    (restored o v w e c).own key = some (.data v w e c) := by
  cases w with
  | false =>
    change Wrote _ _ _ _ (h.setNode i o) ∧ _
    rw [original node]
    exact ⟨.no ⟨_,.own node hit,.readonly⟩ ⟨_,.own node hit,.data⟩,hit⟩
  | true =>
    let first := slot o (trial v) true e c
    let second := slot first v true e c
    have n := Heap.node_setNode node first
    have a : first.own key = some (.data (trial v) true e c) := Object.own_put _ _ _
    have b : second.own key = some (.data v true e c) := Object.own_put _ _ _
    refine ⟨?_,b⟩
    change Wrote _ _ _ _ (h.setNode i second)
    rw [← overwrite h i first second]
    exact .yes ⟨_,.own node hit,.data (.replace node hit)⟩ ⟨_,.own n a,.data⟩
      ⟨_,.own n a,.data (.replace n a)⟩ ⟨_,.own (Heap.node_setNode n second) b,.data⟩

theorem probe {h : Store} (node : h.node i = some o)
    (hit : o.own key = some (.data v w e c)) (path : Parents h i o.prototype) :
    Check h i v w e c (h.setNode i (cleaned o v w e c)) := by
  obtain ⟨write,again⟩ := probeWrite node hit
  have stable := Heap.node_setNode node (restored o v w e c)
  refine ⟨⟨_,node,hit⟩,fun _ => ⟨_,.own node hit,.data⟩,enumerate node hit path,
    distinct v,_,write,?_⟩
  cases c with
  | false => exact .no (.locked stable again rfl) ⟨_,_,stable,again⟩
  | true =>
    change Deleted _ _ _ (h.setNode i ((restored o v w e true).erase key))
    rw [← overwrite h i (restored o v w e true) ((restored o v w e true).erase key)]
    exact .yes (.erase stable again rfl)
      ⟨_,Heap.node_setNode stable _,Object.own_erase _ _⟩

end JsProof.Test262.StackData
