import FlowConditions

/-!
The least budget of a terminating open program. Expansion counts
simultaneously active requests. A continuation after a call runs at
the caller's depth. Local computation and empty continuations cost zero.
The depth is a property of the operational derivation. It need not be
bounded uniformly over all inputs of a function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Conditions

variable {W Q R A B : Type} {m : System W Q R} {handler : Handler W Q R}
  {p : Plan W Q R A} {s t u : W} {a : A} {b : B} {r : R} {q : Q}
  {n d i j : Nat} {k : A → Plan W Q R B}

def Monotone (handler : Handler W Q R) : Prop :=
  ∀ q s (l h : Post W R), (∀ v t, l v t → h v t) → handler q l s → handler q h s

theorem fold_mono (mono : Monotone handler) {l h : Post W A}
    (rel : ∀ v t, l v t → h v t) (proof : fold handler p l s) : fold handler p h s := by
  induction p generalizing s with
  | done => exact rel _ _ proof
  | blocked => exact False.elim proof
  | write _ _ ih => exact ih proof
  | read _ ih => exact ih s proof
  | request q f ih =>
    rw [fold] at proof ⊢
    exact mono q s _ _ (fun v _ => ih v) proof

theorem budget_mono (m : System W Q R) (n : Nat) : Monotone (budget m n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ no => False.elim no
  | succ _ ih =>
    intro q s l h rel proof
    exact ⟨proof.1,fold_mono ih rel proof.2⟩

theorem fold_bind (mono : Monotone handler) {post : Post W B} :
    fold handler (p.bind k) post s ↔
      fold handler p (fun a t => fold handler (k a) post t) s := by
  induction p generalizing s with
  | done | blocked => exact Iff.rfl
  | read _ ih => exact ih s
  | write u _ ih => exact ih (s := u)
  | request q f ih =>
    rw [Plan.bind,fold,fold]
    exact ⟨mono q s _ _ (fun v _ => (ih v).mp),mono q s _ _ (fun v _ => (ih v).mpr)⟩

theorem check_bind {post : Post W B} :
    check m n (p.bind k) post s ↔
      check m n p (fun a t => check m n (k a) post t) s :=
  fold_bind (budget_mono m n)

/-- Every postcondition, every budget, and the same final state.
A certificate therefore establishes both an upper and a lower bound. -/
def Depth (m : System W Q R) (p : Plan W Q R A) (s : W) (a : A) (t : W) (d : Nat) : Prop :=
  ∀ n post, check m n p post s ↔ d ≤ n ∧ post a t

namespace Depth

theorem done : Depth m (.done a) s a s 0 :=
  fun _ _ => ⟨fun proof => ⟨Nat.zero_le _,proof⟩,fun h => h.2⟩

theorem read {f : W → Plan W Q R A} (run : Depth m (f s) s a t d) :
    Depth m (.read f) s a t d := run

theorem write (run : Depth m p u a t d) : Depth m (.write u p) s a t d := run

theorem request {f : R → Plan W Q R A} (ok : m.permit q s)
    (left : Depth m (m.expand q) s r u i) (right : Depth m (f r) u a t j) :
    Depth m (.request q f) s a t (max (i+1) j) := by
  intro n post
  cases n with
  | zero =>
    exact ⟨fun no => False.elim no,
      fun impossible => absurd (Nat.max_le.mp impossible.1).1 (Nat.not_succ_le_zero i)⟩
  | succ n =>
    change (m.permit q s ∧ check m n (m.expand q)
      (fun ans w => check m (n+1) (f ans) post w) s) ↔ _
    rw [left,right,Nat.max_le]
    exact ⟨fun h => ⟨⟨Nat.succ_le_succ h.2.1,h.2.2.1⟩,h.2.2.2⟩,
      fun h => ⟨ok,Nat.le_of_succ_le_succ h.1.1,h.1.2,h.2⟩⟩

theorem send (ok : m.permit q s) (body : Depth m (m.expand q) s r t d) :
    Depth m (.send q) s r t (d+1) := by
  have call := request (f := Plan.done) ok body done
  rw [Nat.max_eq_left (Nat.zero_le _)] at call
  exact call

theorem bind (left : Depth m p s a u i) (right : Depth m (k a) u b t j) :
    Depth m (p.bind k) s b t (max i j) := by
  intro n post
  rw [check_bind,left,right,Nat.max_le,and_assoc]

theorem realized (ran : Runs m p s a t) : ∃ d, Depth m p s a t d := by
  induction ran with
  | done => exact ⟨_,done⟩
  | read _ ih => obtain ⟨_,run⟩ := ih; exact ⟨_,read run⟩
  | write _ ih => obtain ⟨_,run⟩ := ih; exact ⟨_,write run⟩
  | request ok _ _ first rest =>
    obtain ⟨_,left⟩ := first
    obtain ⟨_,right⟩ := rest
    exact ⟨_,request ok left right⟩

theorem runs (cost : Depth m p s a t d) : Runs m p s a t := by
  have result := (cost d (fun x u => x = a ∧ u = t)).mpr ⟨Nat.le_refl _,rfl,rfl⟩
  obtain ⟨_,_,ran,rfl,rfl⟩ := sound result
  exact ran

theorem immediate (test : check m 0 p (fun v w => v = a ∧ w = t) s) :
    Depth m p s a t 0 := by
  obtain ⟨_,_,ran,rfl,rfl⟩ := sound test
  obtain ⟨d,cost⟩ := realized ran
  have zero := Nat.eq_zero_of_le_zero ((cost 0 _).mp test).1
  subst d
  exact cost

theorem unique {a' : A} {t' : W} (one : Depth m p s a t i)
    (two : Depth m p s a' t' j) : i = j ∧ a = a' ∧ t = t' := by
  have l := (one j _).mp ((two j (fun x v => x = a' ∧ v = t')).mpr ⟨Nat.le_refl _,rfl,rfl⟩)
  have r := (two i _).mp ((one i (fun _ _ => True)).mpr ⟨Nat.le_refl _,trivial⟩)
  exact ⟨Nat.le_antisymm l.1 r.1,l.2⟩

end Depth

theorem depth_iff : (∃ d, Depth m p s a t d) ↔ Runs m p s a t :=
  ⟨fun ⟨_,cost⟩ => cost.runs,Depth.realized⟩

theorem check_mono {post goal : Post W A} (higher : i ≤ j)
    (rel : ∀ v t, post v t → goal v t) (proof : check m i p post s) :
    check m j p goal s := by
  obtain ⟨a,t,ran,result⟩ := sound proof
  obtain ⟨_,depth⟩ := Depth.realized ran
  exact (depth j goal).mpr ⟨Nat.le_trans ((depth i post).mp proof).1 higher,rel a t result⟩

/-- If executions in an input family reach arbitrarily large depths,
no finite bound suffices even when the required result is weakened. -/
theorem no_uniform {X : Type} {start : X → W} (goals : X → Post W A)
    (unbounded : ∀ n, ∃ x a t d, Depth m p (start x) a t d ∧ n < d) :
    ¬ ∃ k, ∀ x, check m k p (goals x) (start x) := by
  rintro ⟨k,enough⟩
  obtain ⟨x,_,_,_,cost,lt⟩ := unbounded k
  exact Nat.not_le_of_lt lt ((cost k _).mp (enough x)).1

end JsProof.Flow.Conditions
