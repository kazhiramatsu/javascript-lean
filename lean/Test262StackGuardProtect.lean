import Test262StackNativeFrame
import ObjectIntegrityMutation
import ObjectIntegrityOrdinary

/-!
PreventExtensions, seal and freeze run on each fresh receiver. Their post-heaps determine the rejected creation. Other descriptors can have arbitrary values and attributes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGuard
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

open JsProof.Objects.Integrity (Mutation ordinary close protect)

def protectedObject (o : Object) : Mutation → Object
  | .prevent => close o
  | .set l => protect l o

def changes : List Mutation := [.prevent,.set .sealed,.set .frozen]

theorem applied {h : Store} (seen : h.node i = some o) (unique : o.Unique)
    (m : Mutation) :
    Mutation.run ordinary h i m = some (.normal (.object i),h.setNode i (protectedObject o m)) := by
  cases m with
  | prevent =>
    have ok : ordinary.prevent h i = some (.normal true,h.setNode i (close o)) := by
      dsimp only [ordinary]
      rw [seen]
      rfl
    rw [Mutation.run,ok]; rfl
  | set l =>
    rw [Mutation.run,Integrity.apply,Integrity.run_set seen unique]
    rfl

theorem absent (miss : o.own key = none) (m : Mutation) :
    (protectedObject o m).own key = none ∧ (protectedObject o m).extensible = false := by
  cases m with
  | prevent => exact ⟨miss,rfl⟩
  | set l =>
    refine ⟨?_,rfl⟩
    rw [protectedObject,Integrity.own,miss]; rfl

theorem distinct_home (fresh : start.nodes.length ≤ i) : home ≠ i :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) fresh)

structure Blocked (h : Store) (i : ObjectId) (m : Mutation) (v : Text) (t : Store) : Prop where
  before : ∃ o, h.node i = some o ∧ o.own key = none
  changed : Mutation.run ordinary h i m = some (.normal (.object i),t)
  stopped : ∀ call, setStack call t home (.object i) (text v) = some (.typeError,t)
  after : ∃ o, t.node i = some o ∧ o.own key = none ∧ o.extensible = false
  frame : Frame t

theorem stopped (ready : Frame h) (seen : h.node i = some o) (fresh : start.nodes.length ≤ i)
    (unique : o.Unique) (miss : o.own key = none) (m : Mutation) (v : Text) :
    Blocked h i m v (h.setNode i (protectedObject o m)) := by
  obtain ⟨no,closed⟩ := absent miss m
  have node := Heap.node_setNode seen (protectedObject o m)
  exact ⟨⟨_,seen,miss⟩,applied seen unique m,
    fun call => StackAccess.locked (distinct_home fresh) node closed no call v,
    ⟨_,node,no,closed⟩, frameEdit ready fresh _⟩

def plain : Object := { prototype := some 0 }

inductive Protected : Option (Family × Text) → Mutation → Text → Store → Store → Prop where
  | error : Made h f s i u → Blocked u i m v t → Protected (some (f,s)) m v h t
  | object : place h false plain = (i,u) → Blocked u i m v t → Protected none m v h t

theorem restrictOne (ready : Frame h) (kind : Option (Family × Text)) (m : Mutation) (v : Text) :
    ∃ t, Protected kind m v h t ∧ Frame t := by
  cases kind with
  | none =>
    have blocked := stopped (ready.placed false plain) (ErrorIdentity.place_node h false plain)
      ready.size List.nodup_nil rfl m v
    exact ⟨_,.object rfl blocked,blocked.frame⟩
  | some pair =>
    obtain ⟨f,s⟩ := pair
    have made := make ready f s
    have unique : (object f s).Unique := List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩
    have blocked := stopped made.frame made.node ready.size unique rfl m v
    exact ⟨_,.error made blocked,blocked.frame⟩

inductive Levels (kind : Option (Family × Text)) (v : Text) :
    Store → List Mutation → Store → Prop where
  | done : Levels kind v h [] h
  | step : Protected kind m v h u → Levels kind v u ms t → Levels kind v h (m::ms) t

theorem restrictAll (ready : Frame h) (kind : Option (Family × Text)) (v : Text) (ms : List Mutation) :
    ∃ t, Levels kind v h ms t ∧ Frame t := by
  induction ms generalizing h with
  | nil => exact ⟨_,.done,ready⟩
  | cons m ms ih =>
    obtain ⟨_,a,ok⟩ := restrictOne ready kind m v
    obtain ⟨_,b,after⟩ := ih ok
    exact ⟨_,.step a b,after⟩

end JsProof.Test262.StackGuard
