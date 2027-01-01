import FlowResult

/-!
A deterministic stack machine. Each transition evaluates one instruction,
enters a request or resumes its continuation. A blocked instruction is an
unsupported operation, even when it occurs under a JavaScript handler.
Infinite executions are certified by a set closed under actual transitions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.VM

inductive Stack (W Q R A : Type) : Type → Type 1 where
  | empty : Stack W Q R A A
  | push {B : Type} (resume : R → Plan W Q R B) (rest : Stack W Q R A B) :
      Stack W Q R A R

inductive Config (W Q R A : Type) : Type 1 where
  | active {B : Type} (x : Plan W Q R B) (s : W) (k : Stack W Q R A B)

inductive Status (W Q R A : Type) : Type 1 where
  | more (next : Config W Q R A)
  | stopped (a : A) (s : W)
  | unsupported (reason : String)

variable {W Q R A B : Type} {e : Expansion W Q R}

def start (x : Plan W Q R A) (s : W) : Config W Q R A := .active x s .empty

def step (e : Expansion W Q R) : Config W Q R A → Status W Q R A
  | .active (.done a) s .empty => .stopped a s
  | .active (.done r) s (.push f k) => .more (.active (f r) s k)
  | .active (.blocked reason) _ _ => .unsupported reason
  | .active (.read f) s k => .more (.active (f s) s k)
  | .active (.write t x) _ k => .more (.active x t k)
  | .active (.request q f) s k => .more (.active (e q) s (.push f k))

inductive Trace (e : Expansion W Q R) : Config W Q R A → Config W Q R A → Prop where
  | refl : Trace e c c
  | next : step e c = .more d → Trace e d t → Trace e c t

variable {c d v : Config W Q R A} {s t : W} {a : A}

theorem Trace.trans (first : Trace e c d) (next : Trace e d v) : Trace e c v := by
  induction first with
  | refl => exact next
  | next eq _ ih => exact .next eq (ih next)

theorem forward {x : Plan W Q R B} {r : B} (h : Runs (plain e) x s r t)
    (k : Stack W Q R A B) :
    Trace e (.active x s k) (.active (.done r) t k) := by
  induction h with
  | done => exact .refl
  | read _ ih | write _ ih => exact .next rfl (ih k)
  | request _ _ _ first last =>
    exact .next rfl ((first (.push _ k)).trans (.next rfl (last k)))

inductive Return (e : Expansion W Q R) :
    {B : Type} → Stack W Q R A B → B → W → A → W → Prop where
  | done : Return e .empty answer final answer final
  | push : Runs (plain e) (f r) u b mid → Return e k b mid answer final →
      Return e (.push f k) r u answer final

def Finishes (e : Expansion W Q R) : Config W Q R A → A → W → Prop
  | .active x s k, a, t => ∃ b u, Runs (plain e) x s b u ∧ Return e k b u a t

theorem back (edge : step e c = .more d) (finish : Finishes e d a t) :
    Finishes e c a t := by
  cases c with
  | active x s k =>
    cases x with
    | blocked => cases edge
    | read f =>
      cases edge
      obtain ⟨b,u,run,rest⟩ := finish
      exact ⟨b,u,.read run,rest⟩
    | write u x =>
      cases edge
      obtain ⟨b,v,run,rest⟩ := finish
      exact ⟨b,v,.write run,rest⟩
    | request q f =>
      cases edge
      obtain ⟨r,u,first,middle⟩ := finish
      cases middle with
      | push last rest => exact ⟨_,_,.request trivial first last,rest⟩
    | done b =>
      cases k with
      | empty => cases edge
      | push f tail =>
        cases edge
        obtain ⟨b,u,run,rest⟩ := finish
        exact ⟨_,_,.done,.push run rest⟩

theorem Trace.sound (trace : Trace e c d) (finish : Finishes e d a t) :
    Finishes e c a t := by
  induction trace with
  | refl => exact finish
  | next edge _ ih => exact back edge (ih finish)

theorem execution_iff {x : Plan W Q R A} :
    Trace e (start x s) (start (.done a) t) ↔ Runs (plain e) x s a t := by
  constructor
  · intro trace
    have final : Finishes e (start (.done a) t) a t := ⟨_,_,.done,.done⟩
    obtain ⟨_,_,ran,rest⟩ := trace.sound final
    cases rest
    exact ran
  · intro h
    exact forward h .empty

/-- A fuel-free, productive divergence witness. No assumption about
returning a value is needed for the state after a step. -/
def Spins (e : Expansion W Q R) (c : Config W Q R A) : Prop :=
  ∃ live : Config W Q R A → Prop, live c ∧
    ∀ d, live d → ∃ u, step e d = .more u ∧ live u

theorem Spins.step_next (h : Spins e c) : ∃ u, step e c = .more u ∧ Spins e u := by
  obtain ⟨live,now,advances⟩ := h
  obtain ⟨u,edge,later⟩ := advances c now
  exact ⟨u,edge,live,later,advances⟩

theorem Spins.reached (h : Spins e c) (trace : Trace e c d) : Spins e d := by
  induction trace with
  | refl => exact h
  | next edge _ ih =>
    obtain ⟨_,edge',later⟩ := h.step_next
    cases Status.more.inj (edge'.symm.trans edge)
    exact ih later

theorem Spins.no_result {x : Plan W Q R A} (h : Spins e (start x s)) :
    ¬ Runs (plain e) x s a t := by
  intro ran
  obtain ⟨_,edge,_⟩ := (h.reached (execution_iff.mpr ran)).step_next
  cases edge

theorem Spins.no_error (h : Spins e c) (tr : Trace e c d) (why : String) :
    step e d ≠ .unsupported why := by
  obtain ⟨_,edge,_⟩ := (h.reached tr).step_next
  rw [edge]
  intro bad
  cases bad

theorem Trace.progress (here : Trace e c d)
    (ok : Trace e c (start (.done a) t)) :
    step e d = .stopped a t ∨ ∃ u, step e d = .more u ∧ Trace e u (start (.done a) t) := by
  suffices Trace e d (start (.done a) t) by
    cases this with
    | refl => exact .inl rfl
    | next edge trace => exact .inr ⟨_,edge,trace⟩
  induction here with
  | refl => exact ok
  | next edge _ ih =>
    cases ok with
    | refl => cases edge
    | next edge' tail =>
      cases Status.more.inj (edge'.symm.trans edge)
      exact ih tail

end JsProof.Flow.VM
