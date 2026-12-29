import Test262JSONControlBody

/-! Slice only the universal assertion check. The final slice covers
the remaining suffix, so the kernel cannot drop later inputs. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONControlLoop
open Values

def pending (p : Program) : Nat → List Text
  | 0 => p.inputs
  | n+1 => (pending p n).drop 4

def Part (p : Program) (n : Nat) : Prop :=
  ((pending p n).take 4).all (rejected p.pieces) = true

def Remaining (p : Program) (n : Nat) : Prop :=
  (pending p n).all (rejected p.pieces) = true

theorem combine {test : Text → Bool} {xs : List Text} {n : Nat}
    (head : (xs.take n).all test = true) (tail : (xs.drop n).all test = true) :
    xs.all test = true := by
  induction n generalizing xs with
  | zero => exact tail
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.take_succ_cons,List.all_cons] at head
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp head
      rw [List.all_cons,one]
      exact ih rest tail

theorem join {p n} (one : Part p n) (next : Remaining p (n+1)) : Remaining p n :=
  combine (xs := pending p n) (n := 4) one next

theorem checked {p} (fit : configured p = true)
    (a : Part p 0) (b : Part p 1) (c : Part p 2) (d : Part p 3)
    (e : Part p 4) (f : Part p 5) (g : Part p 6) (suffix : Remaining p 7) :
    check p = true := by
  refine Bool.and_eq_true_iff.mpr ⟨fit,?_⟩
  exact join a (join b (join c (join d (join e (join f (join g suffix))))))

end JsProof.Test262.JSONControlLoop
