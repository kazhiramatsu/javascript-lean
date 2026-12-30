import Test262TemporalPartialCall

/-!
The outer traversal takes one or two values from each nested row
before evaluating the assert.throws message. Preserve the original
argument value for the arrow and reuse the same method-call proof.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
variable {S : Type} {w t u : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j : ObjectId} {xs : Bag} {x : V} {strict : Bool}
open TemporalTypes (Available)
variable {s : Style} {row : Row} {rows : List Row} {y : V} {vs : List V} {a n k : Nat}

open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

def Size (w : World S) (a n : Nat) :=
  IntrinsicOwn.Reads w.heap a lengthKey (.primitive (.number (.ofNat n)))

def Index (w : World S) (a k : Nat) (x : V) :=
  IntrinsicOwn.Reads w.heap a (indexKey k) x

/-- In the one-element case the second IteratorStep is already done. -/
inductive Unpack (w : World S) (a : Nat) (x : V) : Option Text → Prop
  | singleton : Size w a 1 → Index w a 0 x → Size w a 1 → Unpack w a x none
  | pair (msg : Text) : Size w a 2 → Index w a 0 x → Size w a 2 →
      Index w a 1 (.primitive (.text msg)) → Unpack w a x (some msg)

def Obtain (s : Style) (w : World S) (y x : V) (m : Option Text) :=
  if s = .destructure then ∃ a, y = .object a ∧ Unpack w a x m else y = x

theorem obtainRow {m : Option Text} (h : Contents s w y x m) : Obtain s w y x m := by
  unfold Contents at h
  unfold Obtain
  split <;> rename_i eq
  · rw [ite_eq_left eq] at h
    obtain ⟨a,rfl,av⟩ := h
    obtain ⟨len,read⟩ := av.2 _ (World.unchanged _)
    refine ⟨_,rfl,?_⟩
    cases m with
    | none => exact .singleton len (read 0 _ rfl) len
    | some text => exact .pair text len (read 0 _ rfl) len (read 1 _ rfl)
  · rw [ite_eq_right eq] at h
    exact h

/-- forEach caches its bound. Dense element reads witness presence.
    The array iterator checks length even on the final, exhausted step. -/
inductive Visit (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family)
    (i : ObjectId) (s : Style) (a n : Nat) :
    Nat → List Row → List V → World S → World S → Prop
  | done {w : World S} : (s ≠ .forEach → Size w a n) →
      Visit strict r e f i s a n n [] [] w w
  | more {w t u : World S} {x y : V} {row : Row} {k : Nat} {rows : List Row} {vs : List V} :
      (s ≠ .forEach → Size w a n) → k < n → Index w a k y →
      Obtain s w y x row.message → Displayed r s x row.message → Member r f i w →
      Call strict r e f i x w t → Visit strict r e f i s a n (k+1) rows vs t u →
      Visit strict r e f i s a n k (row::rows) (y::vs) w u

theorem visit (strict : Bool) (h : Home r e f w) (obj : Ready r w f i)
    (items : Items r f s w rows vs) (av : Available w a n k vs) :
    ∃ t, Visit strict r e f i s a n k rows vs w t ∧ w.extendsHeap t := by
  induction rows generalizing w vs k with
  | nil =>
    cases items
    have done : k = n := av.1
    rw [done]
    exact ⟨_,.done (fun _ => (av.2 _ (World.unchanged _)).1),World.unchanged _⟩
  | cons row rows ih =>
    cases items with
    | @cons _ _ y ys item tail =>
      obtain ⟨x,content,ev,msg⟩ := item
      obtain ⟨t,ran⟩ := call strict h obj ev
      have ext := ran.frame
      obtain ⟨_,next,tu⟩ := ih (h.more ext) (obj.preserved ext) (tail.more ext) (av.next ext)
      obtain ⟨len,get⟩ := av.2 _ (World.unchanged _)
      have lt : k < n := by
        have width : k + (ys.length + 1) = n := av.1
        rw [← width,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      exact ⟨_,.more (fun _ => len) lt (get 0 _ rfl) (obtainRow content) msg
        (member h obj) ran next,World.append ext tu⟩

end JsProof.Test262.TemporalPartial
