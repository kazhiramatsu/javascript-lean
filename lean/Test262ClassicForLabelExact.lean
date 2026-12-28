import Test262ClassicForLabelCount

/-!
When a ranked loop exits normally at its test, all body visits
were consumed exactly. Abrupt exit at the body saves at least the
final false test. A preserved projection can be used by outer loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLabel
open ClassicFor (Loop Execution Trace Final Tick skip)
open ForOf (Exit Scalar)

variable {S A : Type} {c : Counter S} {s : S} {n : Nat}

def Exhausted (c : Counter S) (n : Nat) (a : Span S) :=
  a.final.phase = .test ∧ a.tests = n+1 ∧ c.left a.final.state = 0

def Early (c : Counter S) (n : Nat) (a : Span S) :=
  a.final.phase = .body ∧ a.tests ≤ n ∧ a.final.exit.continues c.labels = false

theorem fill_continue (e : Exit) (v : Scalar) (labels) :
    (e.fill (some v)).continues labels = e.continues labels := by
  cases e with
  | normal x | stop _ x => cases x <;> rfl
  | next z x => cases x <;> cases z <;> rfl
  | raised | leave => rfl

theorem classification (fall : Falling c) (eq : c.left s = n) (v : Scalar) :
    Exhausted c n (scan c n v s) ∨ Early c n (scan c n v s) := by
  induction n generalizing s v with
  | zero => exact .inl ⟨rfl,rfl,eq⟩
  | succ n ih =>
    rw [scan]
    dsimp only
    cases h : (c.body s).1.continues c.labels with
    | false =>
      exact .inr ⟨rfl,Nat.succ_le_succ (Nat.zero_le _),(fill_continue _ v _).trans h⟩
    | true =>
      have active : 0 < c.left s := by rw [eq];exact Nat.succ_pos _
      have lower := Nat.succ.inj ((fall s active h).trans eq)
      rcases ih lower ((c.body s).1.carried v) with ⟨a,b,d⟩ | ⟨a,b,d⟩
      · exact .inl ⟨a,congrArg Nat.succ b,d⟩
      · exact .inr ⟨a,Nat.succ_le_succ b,d⟩

theorem rank_limit (fall : Falling c) (initial : S) :
    (c.run initial).tests ≤ c.left (c.init initial)+1 := by
  rcases classification fall (s := c.init initial) rfl .undef with ⟨_,length,_⟩ | ⟨_,bound,_⟩
  · exact Nat.le_of_eq length
  · exact Nat.le.step bound

theorem sufficient (fall : Falling c) (initial : S) :
    ClassicFor.run c.machine c.labels (c.left (c.init initial)+1) initial =
      some (c.run initial).final :=
  ((execution fall initial).exact _).1.mpr (rank_limit fall initial)

structure Preserves (c : Counter S) (f : S → A) : Prop where
  init : ∀ s, f (c.init s) = f s
  body : ∀ s, f (c.body s).2 = f s
  bump : ∀ s, f (c.bump s) = f s

theorem Preserves.scan {f : S → A} (kept : Preserves c f) (n : Nat) (v : Scalar) (s : S) :
    f (scan c n v s).final.state = f s := by
  induction n generalizing s v with
  | zero => rfl
  | succ n ih =>
    rw [ClassicForLabel.scan]
    dsimp only
    cases h : (c.body s).1.continues c.labels with
    | false => exact kept.body s
    | true => exact (ih _ _).trans ((kept.bump _).trans (kept.body s))

theorem Preserves.run {f : S → A} (kept : Preserves c f) (s : S) :
    f (c.run s).final.state = f s := (kept.scan _ _ _).trans (kept.init s)

end JsProof.Test262.ClassicForLabel
