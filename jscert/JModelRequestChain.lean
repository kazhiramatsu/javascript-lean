import JModelRequestEval

/-!
Connect a monotone family of depth-limited interpreters to an unbounded
request machine. A finite trace can use different depths in its subcalls.
Taking the maximum works because additional depth preserves results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.RequestLayer
open Flow
variable {W Q R A : Type}
abbrev Chain (W Q R : Type) := Nat → Interpreter W Q R

structure Implements (e : Expansion W Q R) (f : Chain W Q R) : Prop where
  zero : ∀ q s, f 0 q s = none
  step : ∀ n q s, f (n+1) q s = run (f n) (e q) s
  stable : ∀ {n m : Nat}, n ≤ m → ∀ q s r t, f n q s = some (r,t) → f m q s = some (r,t)

def Terminates (f : Chain W Q R) : Spec W Q R := fun q s r t =>
  ∃ n, f n q s = some (r,t)

variable {e : Expansion W Q R} {f : Chain W Q R} {s t : W} {q : Q} {r : R}
  {p : Plan W Q R A} {a : A}

theorem Implements.bound (impl : Implements e f) (ok : Allows (Terminates f) p s a t) :
    ∃ n, ∀ m, n ≤ m → run (f m) p s = some (a,t) := by
  induction p generalizing s with
  | done =>
    rw [Allows] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨0,fun _ _ => rfl⟩
  | blocked => exact False.elim ok
  | read g ih => exact ih s ok
  | write u rest ih => exact ih ok
  | request req k ih =>
    rw [Allows] at ok
    obtain ⟨value,u,⟨i,returned⟩,tail⟩ := ok
    obtain ⟨j,after⟩ := ih value tail
    refine ⟨max i j,?_⟩
    intro m ge
    have ready := impl.stable (Nat.le_trans (Nat.le_max_left i j) ge) _ _ _ _ returned
    rw [run,ready]
    exact after m (Nat.le_trans (Nat.le_max_right i j) ge)

theorem Implements.closed (impl : Implements e f) (q : Q) (s : W) (r : R) (t : W)
    (ok : Allows (Terminates f) (e q) s r t) : Terminates f q s r t := by
  obtain ⟨n,large⟩ := impl.bound ok
  exact ⟨n+1,(impl.step n q s).trans (large _ (Nat.le_refl n))⟩

theorem Implements.expand (impl : Implements e f) {n : Nat} (ok : f n q s = some (r,t)) :
    Runs (plain e) (e q) s r t := by
  induction n generalizing q s r t with
  | zero =>
    rw [impl.zero] at ok
    cases ok
  | succ n ih =>
    rw [impl.step] at ok
    exact realize ok (fun _ _ _ _ => ih)

theorem Implements.iff (impl : Implements e f) :
    Runs (plain e) (.send q) s r t ↔ Terminates f q s r t := by
  constructor
  · intro hit
    exact send.mp (induction_rule impl.closed hit)
  · rintro ⟨_,ok⟩
    exact Runs.send_iff.mpr ⟨trivial,impl.expand ok⟩

theorem Implements.trace (impl : Implements e f) :
    VM.Trace e (VM.start (.send q) s) (VM.start (.done r) t) ↔ Terminates f q s r t :=
  VM.execution_iff.trans impl.iff

end JsProof.JSCert.Registered.RequestLayer
