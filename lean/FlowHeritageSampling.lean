import FlowHeritageRules
import SuperCall

/-!
The Test262 SuperCall model takes total operations. A finite observation of
a Flow operation uses an extra error tag for an incomplete observation.
It can never stand for a JavaScript exception. Each successful derivation
has an exact observation for every sufficiently large bound.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Heritage.Sampling

abbrev Result (A : Type) := SuperCall.Reply World (Option Abrupt) A
abbrev Op (A : Type) := Nat → World → Result A

variable {A B : Type} {s u t : World} {m : Module} {p : Action A} {q : A → Action B}
  {x : Exit A} {y : Exit B} {n : Nat} {one : Op A} {next : A → Op B}

def tag : Exit A → Except (Option Abrupt) A
  | .ok a => .ok a
  | .error e => .error (some e)

def sample (m : Module) (p : Action A) : Op A := fun n s =>
  match run (expand m) n p s with
  | .done r t => (tag r,t)
  | .blocked _ | .exhausted => (.error none,s)

def seq (one : Op A) (next : A → Op B) : Op B := fun n s =>
  match one n s with
  | (.error e,t) => (.error e,t)
  | (.ok a,t) => next a n t

structure Models (m : Module) (p : Action A) (one : Op A) : Prop where
  sound : ∀ {s n x t}, one n s = (tag x,t) → Runs (system m) p s x t
  complete : ∀ {s x t}, Runs (system m) p s x t → ∃ n, ∀ k ≥ n, one k s = (tag x,t)

theorem actual (m : Module) (p : Action A) : Models m p (sample m p) := by
  constructor
  · intro s n x t eq
    rw [sample] at eq
    cases hit : run (expand m) n p s with
    | done y u =>
      rw [hit] at eq
      cases x <;> cases y <;> cases eq <;> exact run_sound (m := system m) hit
    | blocked | exhausted =>
      rw [hit] at eq
      cases x <;> cases eq
  · intro s x t h
    obtain ⟨n,done⟩ := h.complete
    exact ⟨n,fun k large => by
      have hit : run (expand m) k p s = .done x t := done k large
      rw [sample,hit]⟩

theorem Models.bind (first : Models m p one) (tail : ∀ a, Models m (q a) (next a)) :
    Models m (Act.bind p q) (seq one next) := by
  constructor
  · intro s n y t eq
    rw [seq] at eq
    obtain ⟨r,u,hit⟩ := (show ∃ r u, one n s = (r,u) from ⟨_,_,rfl⟩)
    rw [hit] at eq
    cases r with
    | ok a => exact (first.sound (x := .ok a) hit).thenDo ((tail a).sound eq)
    | error e =>
      cases e with
      | none => cases y <;> cases eq
      | some err =>
        cases y <;> cases eq
        exact (first.sound (x := .error err) hit).aborted
  · intro s y t ran
    rw [Act.bind,Runs.bind_iff] at ran
    obtain ⟨r,u,head,rest⟩ := ran
    obtain ⟨n,ok⟩ := first.complete head
    cases r with
    | error e =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
      exact ⟨n,fun k large => by rw [seq,ok k large]; rfl⟩
    | ok a =>
      obtain ⟨j,done⟩ := (tail a).complete rest
      refine ⟨max n j,fun k large => ?_⟩
      rw [seq,ok k (Nat.max_le.mp large).1]
      exact done k (Nat.max_le.mp large).2

theorem Models.iff (h : Models m p one) :
    Runs (system m) p s x t ↔ ∃ n, one n s = (tag x,t) := by
  constructor
  · intro ran
    obtain ⟨n,done⟩ := h.complete ran
    exact ⟨n,done n (Nat.le_refl _)⟩
  · rintro ⟨n,ok⟩
    exact h.sound ok

theorem Models.same (h : Models m p one) {other : Op A}
    (eq : ∀ n s, other n s = one n s) : Models m p other := by
  constructor
  · intro s n x t ok
    rw [eq] at ok
    exact h.sound ok
  · intro s x t ok
    obtain ⟨n,done⟩ := h.complete ok
    exact ⟨n,fun k large => (eq k s).trans (done k large)⟩

end JsProof.Flow.Heritage.Sampling
