import FlowObserve

/-!
Reverse transfer for completed operations. A reference result exists for
all sufficiently large operation budgets. It can depend on the budget,
as happens when a prepared loop stores its operation table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Observation
open Objects (Outcome)

abbrev ReferenceOp (A : Type) := Nat → Heap → Option (Outcome Slots A)

def Reflects (m : Module) (s : World) (p : Action A)
    (ref : ReferenceOp B) (encode : Nat → A → B) : Prop :=
  ∀ h (r : Objects.Completion A) t,
    Runs (system m) p {s with heap := h} (exit id r) t →
    t = {s with heap := t.heap} ∧
    ∃ n, ∀ k ≥ n, ref k h = some (r.map (encode k), t.heap)

def StableAt (m : Module) (s : World) (p : Action A) : Prop :=
  ∀ r t, Runs (system m) p s r t → t.frames = s.frames ∧ t.receiver = s.receiver

def Stable (m : Module) (p : Action A) : Prop := ∀ s, StableAt m s p

variable {m : Module} {s : World} {A B C D : Type}
  {a : A} {p : Action A} {ref : ReferenceOp B} {f : Nat → A → B} {g : Nat → C → D}

theorem record_exit (r : Objects.Completion A) : record (exit id r) = some r := by
  cases r <;> rfl

theorem reflect_observe (stable : Stable m p) (s : World) :
    Reflects m s p (fun n h => observe m s n h p) (fun _ => id) := by
  intro h r t ran
  have same : t.frames = s.frames ∧ t.receiver = s.receiver := stable {s with heap := h} _ _ ran
  refine ⟨?_,?_⟩
  · cases t; cases s; obtain ⟨rfl,rfl⟩ := same; rfl
  obtain ⟨n,all⟩ := ran.complete
  refine ⟨n,fun k hk => ?_⟩
  have done := all k hk
  change run (expand m) k _ _ = _ at done
  dsimp only
  rw [observe,done]
  dsimp only
  rw [ite_eq_left same,record_exit]
  cases r <;> rfl

theorem Reflects.pure {values : Nat → B} (same : ∀ n, values n = f n a) :
    Reflects m s (Act.pure a) (fun n h => some (.normal (values n),h)) f := by
  intro h r t ran
  obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
  cases r <;> cases eq
  exact ⟨rfl,0,fun n _ => by dsimp only; rw [same]; rfl⟩

theorem Reflects.typeError :
    Reflects m s (Act.stop .typeError) (fun _ h => some (.typeError,h)) f := by
  intro h r t ran
  obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
  cases r <;> cases eq
  exact ⟨rfl,0,fun _ _ => rfl⟩

theorem Reflects.bind {cont : A → Action C} {next : Nat → B → Heap → Option (Outcome Slots D)}
    (first : Reflects m s p ref f)
    (rest : ∀ x, Reflects m s (cont x) (fun k => next k (f k x)) g) :
    Reflects m s (Act.bind p cont)
      (fun k h => (ref k h).bind fun u => u.bind (next k)) g := by
  intro h r t ran
  obtain ⟨a,u,left,right⟩ := Runs.bind_iff.mp ran
  cases a with
  | ok x =>
    obtain ⟨same,n,before⟩ := first _ (.normal x) u left
    change Runs _ (cont x) u _ _ at right
    rw [same] at right
    obtain ⟨agree,l,after⟩ := rest x u.heap r t right
    refine ⟨agree,max n l,fun k hk => ?_⟩
    have both := Nat.max_le.mp hk
    dsimp only
    rw [before k both.1]
    exact after k both.2
  | error e =>
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp right
    cases r with
    | normal => cases eq
    | typeError =>
      cases eq
      obtain ⟨same,n,before⟩ := first _ .typeError _ left
      exact ⟨same,n,fun k hk => by dsimp only; rw [before k hk]; rfl⟩
    | throwValue v =>
      cases eq
      obtain ⟨same,n,before⟩ := first _ (.throwValue v) _ left
      exact ⟨same,n,fun k hk => by dsimp only; rw [before k hk]; rfl⟩

theorem Reflects.map {cont : A → C} {next : Nat → B → D}
    (first : Reflects m s p ref f) (same : ∀ k x, next k (f k x) = g k (cont x)) :
    Reflects m s (Act.bind p fun x => Act.pure (cont x))
      (fun k h => (ref k h).map (Outcome.map (next k))) g := by
  intro h r t ran
  have other := first.bind (cont := fun x => Act.pure (cont x))
    (next := fun k y h => some (.normal (next k y),h))
    (g := g) (fun x => Reflects.pure fun k => same k x)
  obtain ⟨state,n,seen⟩ := other h r t ran
  refine ⟨state,n,fun k hk => ?_⟩
  have ok := seen k hk
  dsimp only at ok ⊢
  cases result : ref k h with
  | none => rw [result] at ok; cases ok
  | some pair =>
    obtain ⟨res,u⟩ := pair
    rw [result] at ok
    cases res <;> exact ok

end JsProof.Flow.Observation
