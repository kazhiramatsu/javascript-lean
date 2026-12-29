import Test262StackBorrowAssignment

/-!
A successful delete on a fresh receiver does nothing. After installation and an own data read the second delete restores the original heap, so the inherited lookup again returns a string. No equality of implementation-defined stack strings is assumed.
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

open StackData (installed)

structure Restored (h : Store) (i : ObjectId) (f : Family) (s v : Text) : Prop where
  noOp : Deletion.Removed h i key (.normal true,h)
  absent : h.node i = some (object f s) ∧ (object f s).own key = none
  direct : ∀ r, getStack r h (.object i) = (.normal (text (r h i)),h)
  write : setStack unused h home (.object i) (text v) =
      some (.normal .undef,installed h i (object f s) v)
  read : let u := installed h i (object f s) v
         (∃ o, u.node i = some o ∧ o.own key = some (.fresh (text v))) ∧
         ∀ r, Get (callbacks r) u i key (.object i) 1 (.normal (text v),u)
  remove : Deletion.Removed (installed h i (object f s) v) i key (.normal true,h)
  inherited : ∀ r, Get (callbacks r) h i key (.object i) (depth f) (.normal (text (r h i)),h)

theorem restore (ready : Frame h) (made : Made h f s i u) (v : Text) : Restored u i f s v := by
  have fresh : start.nodes.length ≤ i := by
    have eq : i = h.nodes.length := congrArg Prod.fst made.birth.symm
    rw [eq]; exact ready.size
  let newD := Descriptor.fresh (text v)
  let o := (object f s).put key newD
  have node := Heap.node_setNode made.node o
  have own : o.own key = some newD := Object.own_put _ _ _
  refine ⟨.missing made.node rfl,⟨made.node,rfl⟩,hasString made.marked,
    StackAccess.installed (distinct_home fresh) made.node rfl rfl unused v,
    ⟨⟨_,node,own⟩,fun _ => ⟨_,.own node own,.data⟩⟩,?_,StackNative.brandGet made.lookup made.marked⟩
  have removed := Deletion.Removed.erase node own rfl
  have old : o.erase key = object f s := rfl
  rw [StackData.overwrite,old,StackData.original made.node] at removed
  exact removed

inductive Op where
  | delete (s v : Text)
  | assign (s v : Text)
  deriving Repr, Lean.ToExpr

inductive Step : Op → Store → Family → Store → Prop where
  | delete : Made h f s i t → Restored t i f s v → Step (.delete s v) h f t
  | assign : Made h f s i u → Written u i v t → Step (.assign s v) h f t

inductive Loop (x : Op) : Store → List Family → Store → Prop where
  | done : Loop x h [] h
  | step : Step x h f u → Loop x u fs t → Loop x h (f::fs) t

theorem action (x : Op) (f : Family) (ready : Frame h) :
    ∃ t, Step x h f t ∧ Frame t := by
  cases x with
  | delete s v =>
    have made := make ready f s
    exact ⟨_,.delete made (restore ready made v),made.frame⟩
  | assign s v =>
    have made := make ready f s
    have set := written ready made v
    exact ⟨_,.assign made set,set.frame⟩

theorem throughout (x : Op) (fs : List Family) (ready : Frame h) :
    ∃ t, Loop x h fs t ∧ Frame t := by
  induction fs generalizing h with
  | nil => exact ⟨_,.done,ready⟩
  | cons f fs ih =>
    obtain ⟨u,first,ok⟩ := action x f ready
    obtain ⟨t,rest,last⟩ := ih ok
    exact ⟨_,.step first rest,last⟩

end JsProof.Test262.StackBorrow
