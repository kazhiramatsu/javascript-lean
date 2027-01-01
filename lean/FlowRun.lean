import FlowPlan

/-!
Fuel limits the height of a derivation, including both children of a request.
The executable evaluator neither supplies nor inspects contracts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

inductive Attempt (W A : Type) where
  | done (a : A) (state : W)
  | blocked (reason : String)
  | exhausted
  deriving Repr

variable {W Q R A : Type}

/-- The extra unit at each request bounds its two subderivations independently. -/
def run (expand : Expansion W Q R) : {A : Type} → Nat → Plan W Q R A → W → Attempt W A
  | _, 0, _, _ => .exhausted
  | _, _+1, .blocked reason, _ => .blocked reason
  | _, _+1, .done a, s => .done a s
  | _, n+1, .read f, s => run expand n (f s) s
  | _, n+1, .write u x, _ => run expand n x u
  | _, n+1, .request q f, s =>
    match run expand n (expand q) s with
    | .done r u => run expand n (f r) u
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

variable {m : System W Q R} {x : Plan W Q R A} {s t : W} {a : A}

theorem Runs.complete (h : Runs m x s a t) :
    ∃ n, ∀ k ≥ n, run m.expand k x s = .done a t := by
  induction h with
  | done => exact ⟨1,by rintro (_|k) hk; contradiction; rfl⟩
  | read _ ih | write _ ih =>
    obtain ⟨n,finish⟩ := ih
    refine ⟨n+1,?_⟩
    rintro (_|k) hk
    · exact absurd hk (Nat.not_succ_le_zero _)
    · exact finish k (Nat.le_of_succ_le_succ hk)
  | request _ _ _ left right =>
    obtain ⟨l,hl⟩ := left
    obtain ⟨r,hr⟩ := right
    refine ⟨max l r + 1,?_⟩
    rintro (_|k) hk
    · exact absurd hk (Nat.not_succ_le_zero _)
    · have bounds := Nat.max_le.mp (Nat.le_of_succ_le_succ hk)
      rw [run,hl k bounds.1]
      exact hr k bounds.2

theorem run_sound {n : Nat} (h : run m.expand n x s = .done a t) :
    Runs m.erase x s a t := by
  induction n generalizing A s x a t with
  | zero => cases h
  | succ n ih =>
    cases x with
    | blocked => cases h
    | done v => cases h; exact .done
    | read f => exact .read (ih h)
    | write u y => exact .write (ih h)
    | request q f =>
      rw [run] at h
      cases first : run m.expand n (m.expand q) s with
      | done r u => rw [first] at h; exact .request trivial (ih first) (ih h)
      | _ => rw [first] at h; cases h

theorem run_iff : Runs m.erase x s a t ↔ ∃ n, run m.expand n x s = .done a t := by
  constructor
  · intro h
    obtain ⟨n,ok⟩ := h.complete
    exact ⟨n,ok n (Nat.le_refl _)⟩
  · rintro ⟨_,h⟩; exact run_sound h

/-- Any two finite executions agree, even if their policies differ. -/
theorem Runs.unique {m' : System W Q R} {b : A} {u : W}
    (same : m.expand = m'.expand) (left : Runs m x s a t) (right : Runs m' x s b u) :
    a = b ∧ t = u := by
  obtain ⟨l,hl⟩ := left.complete
  obtain ⟨r,hr⟩ := right.complete
  rw [same] at hl
  exact Attempt.done.inj ((hl _ (Nat.le_max_left l r)).symm.trans (hr _ (Nat.le_max_right l r)))

theorem Runs.deterministic {b : A} {u : W} (left : Runs m x s a t)
    (right : Runs m x s b u) : a = b ∧ t = u := left.unique rfl right

theorem wp.result {post : Post W A} (h : wp m x post s)
    (exec : Runs m.erase x s a t) : post a t := by
  obtain ⟨b,u,run,ok⟩ := h
  obtain ⟨rfl,rfl⟩ := run.erase.deterministic exec
  exact ok

end JsProof.Flow
