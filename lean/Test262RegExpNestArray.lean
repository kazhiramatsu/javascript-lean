import Test262RegExpNestValues

/-! Execute the expected array construction independently of the
pattern. A non-strict numeric loop bound supplies one more item than
the nesting depth. The alternative singleton initializer has no pushes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNest
open Objects
open Values (Text Number)
open Objects.RegExpNest (Dense empty single value captures)
open StringScripts (World getter)
open Strings.CallbackLog (Pushed)
open Arrays (maxLength)

inductive Fill (s : Text) (m j n : Nat) : Nat → World → Object → World → Object → Prop
  | done : (Number.ofNat (n+1)).le (.ofNat n) = false →
      Fill s m j n (n+1) h o h o
  | next : (Number.ofNat i).le (.ofNat n) = true → Frame s m j h o →
      Get getter h j pushKey (.object j) 3 (.normal (.object pushId),h) →
      Search h 1 (Assign.indexKey i) 2 none → Pushed o i (value s) a →
      Increment i → Fill s m j n (i+1) (h.setNode j a) a t z → Fill s m j n i h o t z

theorem fill (ok : Valid s n) (frame : Frame s m j h o) (dense : Dense s i o)
    (remaining : i+k = n+1) :
    ∃ t z, Fill s m j n i h o t z ∧ Frame s m j t z ∧ Dense s (n+1) z := by
  have small := Nat.le_of_succ_le ok.exact
  induction k generalizing i h o with
  | zero =>
    rw [Nat.add_zero] at remaining
    subst i
    refine ⟨h,o,.done ?_,frame,dense⟩
    rw [Number.natural_le ok.exact small,decide_eq_false (Nat.not_succ_le_self _)]
  | succ k ih =>
    have next : i+1+k = n+1 := by rw [Nat.succ_add];exact remaining
    have le : i ≤ n := Nat.le_of_succ_le_succ
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq next))
    have room := Nat.lt_of_le_of_lt le ok.small
    have step := (Number.natural_le (Nat.le_trans le small) small).trans (decide_eq_true le)
    obtain ⟨pushed,after⟩ := dense.append room
    obtain ⟨t,z,more,elements,filled⟩ := ih (frame.update _) after next
    exact ⟨t,z,.next step frame (frame.roots.lookup frame.expectedAt dense)
      (frame.roots.indexed room) pushed (increment (Nat.le_trans (Nat.succ_le_succ le) ok.exact))
      more,elements,filled⟩

inductive Construct (s : Text) (m n : Nat) : Bool → ObjectId → World → Object → Prop
  | direct : Arrays.literal (some 1) [some (value s)] = some (single s) →
      (afterExec s m).allocate (single s) = (j,t) → Construct s m n false j t (single s)
  | pushed : Arrays.literal (some 1) [] = some empty →
      (afterExec s m).allocate empty = (j,h) → Fill s m j n 0 h empty t o →
      Construct s m n true j t o

theorem constructArray (ok : Valid s n) (m : Nat) (many : Bool) :
    ∃ j t o, Construct s m n many j t o ∧ Frame s m j t o ∧ Dense s (captures many n + 1) o := by
  cases many with
  | false =>
    exact ⟨_,_,_,.direct rfl rfl,allocate s m (single s),Objects.RegExpNest.single_dense _⟩
  | true =>
    obtain ⟨t,o,steps,frame,dense⟩ := fill ok (allocate s m empty)
      (Objects.RegExpNest.empty_dense _) (Nat.zero_add _)
    exact ⟨_,t,o,.pushed rfl rfl steps,frame,dense⟩

end JsProof.Test262.RegExpNest
