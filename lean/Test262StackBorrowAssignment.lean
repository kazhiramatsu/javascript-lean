import Test262StackDataLiteral

/-!
PutValue through an inherited accessor delegates to the actual setter with the original receiver. In strict and sloppy callers, an abrupt completion is never converted to silent failure. A successful write returns normally and shadows the getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackBorrow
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

open StackData (installed Round trip)

def Assign (h : Store) (i : ObjectId) (v : V) (out : Outcome (List ObjectId) Unit) :=
  ∀ r strict, ∃ result, Set (callbacks r) h i key v (.object i) h.nodes.length result ∧
    Compound.setResult strict result = out

theorem inherited {h : Store}
    (found : Search h i key h.nodes.length (some ⟨home,Realm.local_.desc⟩)) (v : V)
    (r : Render) :
    Set (callbacks r) h i key v (.object i) h.nodes.length
      (Outcome.map (fun _ => true)
        ((setStack unused h home (.object i) v).getD (.throwValue (.symbol 999),h))) :=
  ⟨_,found,.setter⟩

theorem rejected {h : Store}
    (found : Search h i key h.nodes.length (some ⟨home,Realm.local_.desc⟩))
    (fail : setStack unused h home (.object i) v = some (.typeError,h)) :
    Assign h i v (.typeError,h) := by
  intro r strict
  have sent := inherited found v r
  rw [fail] at sent
  exact ⟨_,sent,rfl⟩

theorem accepted {h : Store}
    (found : Search h i key h.nodes.length (some ⟨home,Realm.local_.desc⟩))
    (ok : setStack unused h home (.object i) v = some (.normal .undef,u)) :
    Assign h i v (.normal (),u) := by
  intro r strict
  have sent := inherited found v r
  rw [ok] at sent
  exact ⟨_,sent,rfl⟩

theorem homeFailure (ready : Frame h) (v : Text) :
    Assign h home (text v) (.typeError,h) :=
  rejected (StackGuard.lookupOne ready.original.home ready.original.own)
    (StackAccess.refuses_home _ _ _ _)

theorem headroom (ready : Frame h) (f : Family) : depth f ≤ h.nodes.length :=
  Nat.le_trans (show depth f ≤ start.nodes.length by cases f <;> decide) ready.size

def values : List V := [.primitive .null,.primitive (.number .posZero),.undef]

inductive Unchanged (h : Store) (i : ObjectId) : List V → Prop where
  | nil : Unchanged h i []
  | more : Assign h i v (.typeError,h) → Unchanged h i rest → Unchanged h i (v::rest)

theorem three (made : Made h f s i t) : Unchanged t i values := by
  have atHome := made.lookup.mono (headroom made.frame f)
  exact .more (rejected atHome rfl) (.more (rejected atHome rfl) (.more (rejected atHome rfl) .nil))

structure Written (t : Store) (i : ObjectId) (v : Text) (u : Store) : Prop where
  errors : Unchanged t i values
  still : ∀ r, getStack r t (.object i) = (.normal (text (r t i)),t)
  wrote : Assign t i (text v) (.normal (),u)
  read : ∀ r, Get (callbacks r) u i key (.object i) 1 (.normal (text v),u)
  frame : Frame u

theorem written (ready : Frame h) (made : Made h f s i t) (v : Text) :
    Written t i v (installed t i (object f s) v) := by
  have fresh : start.nodes.length ≤ i := by
    have eq : i = h.nodes.length := congrArg Prod.fst made.birth.symm
    rw [eq]; exact ready.size
  have sent := StackAccess.installed (distinct_home fresh) made.node rfl rfl unused v
  exact ⟨three made,hasString made.marked,
    accepted (made.lookup.mono (headroom made.frame f)) sent,fun _ =>
      ⟨_,.own (Heap.node_setNode made.node _) (Object.own_put _ _ _),.data⟩,
    frameEdit made.frame fresh _⟩

def fake := StackData.Origin.fake.view
def afterPlain := (place start false fake).2

theorem writesPlain (v : Text) :
    Frame afterPlain ∧
    Assign afterPlain start.nodes.length (text v)
      (.normal (),installed afterPlain start.nodes.length fake v) ∧
    Round afterPlain start.nodes.length fake v := by
  have ready := initial.placed false fake
  have seen := ErrorIdentity.place_node start false fake
  have loop := trip seen (distinct_home initial.size) rfl rfl (StackData.toHome ready initial.size) v
  have hit := Search.parent seen (show fake.own key = none from rfl)
    (show fake.prototype = some home from rfl) (ready.find .error)
  exact ⟨ready,accepted (hit.mono (headroom ready .error)) (loop.returns _),loop⟩

end JsProof.Test262.StackBorrow
