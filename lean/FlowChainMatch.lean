import FlowChainRules
import FlowCompletion
import Test262ChainFlowRun

/-!
A pointwise correspondence between a source action and a Test262
observation. The two heaps need not have the same representation.
The existential hides the rest of the final world and retains its heap projection.
A missing observation rules out every terminating source execution.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.OptionalChain
open Objects (Outcome Completion)
open Objects.Compound (chain)
variable {S A B C D : Type} {sys : Machine} {view : World → Objects.Heap S}
  {s t : World} {f : B → A} {g : D → C} {p : Action A} {obs : Option (Outcome S B)}

def Matches (sys : Machine) (view : World → Objects.Heap S) (f : B → A) (s : World)
    (p : Action A) (obs : Option (Outcome S B)) : Prop :=
  ∀ r h, (∃ t, Runs sys p s r t ∧ view t = h) ↔
    ∃ c, obs = some (c,h) ∧ Observation.exit f c = r

theorem Matches.pure (x : B) :
    Matches sys view f s (Act.pure (f x)) (some (.normal x,view s)) := by
  intro r h
  constructor
  · rintro ⟨_,ran,rfl⟩
    cases ran
    exact ⟨_,rfl,rfl⟩
  · rintro ⟨_,eq,rfl⟩
    cases eq
    exact ⟨_,.done,rfl⟩

theorem Matches.forward (same : Matches sys view f s p obs)
    {r : Exit A} (ran : Runs sys p s r t) :
    ∃ c, obs = some (c,view t) ∧ Observation.exit f c = r :=
  (same _ _).mp ⟨t,ran,rfl⟩

theorem Matches.backward (same : Matches sys view f s p obs)
    {c h} (hit : obs = some (c,h)) :
    ∃ t, Runs sys p s (Observation.exit f c) t ∧ view t = h :=
  (same _ _).mpr ⟨c,hit,rfl⟩

theorem Matches.weaken {p' : Action A} (same : Matches sys view f s p obs)
    (eq : ∀ r t, Runs sys p' s r t ↔ Runs sys p s r t) :
    Matches sys view f s p' obs := by
  intro r h
  exact (exists_congr fun t => and_congr (eq r t) Iff.rfl).trans (same r h)

/-- The continuation is required only at pairs of reached states.
Exceptions in the head propagate with the state they produced. -/
theorem Matches.bind {k : A → Action C}
    {next : B → Objects.Heap S → Option (Outcome S D)} (first : Matches sys view f s p obs)
    (tail : ∀ b t, obs = some (.normal b,view t) → Runs sys p s (.ok (f b)) t →
      Matches sys view g t (k (f b)) (next b (view t))) :
    Matches sys view g s (Act.bind p k) (chain obs next) := by
  intro r h
  constructor
  · rintro ⟨t,ran,rfl⟩
    obtain ⟨a,u,left,right⟩ := Runs.bind_iff.mp ran
    obtain ⟨c,eq,rfl⟩ := first.forward left
    rw [eq]
    cases c with
    | typeError | throwValue => cases right; exact ⟨_,rfl,rfl⟩
    | normal b => exact (tail b u eq left).forward right
  · rintro ⟨c,hit,rfl⟩
    cases eq : obs with
    | none => rw [eq] at hit; cases hit
    | some pair =>
      obtain ⟨a,u⟩ := pair
      obtain ⟨w,left,rfl⟩ := first.backward eq
      rw [eq] at hit
      cases a with
      | typeError | throwValue =>
        cases hit
        exact ⟨_,.aborted left,rfl⟩
      | normal b =>
        obtain ⟨t,right,same⟩ := (tail b w eq left).backward hit
        exact ⟨_,left.thenDo right,same⟩

theorem sequence_iff {k : A → Action B} {next : B → Action C} {r : Exit C} :
    Runs sys (Act.bind (Act.bind p k) next) s r t ↔
      Runs sys (Act.bind p (fun x => Act.bind (k x) next)) s r t := by
  constructor
  · intro ran
    obtain ⟨b,u,both,rest⟩ := Runs.bind_iff.mp ran
    obtain ⟨a,w,first,last⟩ := Runs.bind_iff.mp both
    cases a with
    | error => cases last; cases rest; exact .aborted first
    | ok => exact first.thenDo (Runs.bind_iff.mpr ⟨_,_,last,rest⟩)
  · intro ran
    obtain ⟨a,w,first,both⟩ := Runs.bind_iff.mp ran
    cases a with
    | error => cases both; exact .aborted (.aborted first)
    | ok =>
      obtain ⟨b,u,last,rest⟩ := Runs.bind_iff.mp both
      exact Runs.bind_iff.mpr ⟨_,_,first.thenDo last,rest⟩

theorem chain_assoc (x : Option (Outcome S A))
    (k : A → Objects.Heap S → Option (Outcome S B))
    (next : B → Objects.Heap S → Option (Outcome S C)) :
    chain (chain x k) next = chain x (fun a h => chain (k a h) next) := by
  cases x with
  | none => rfl
  | some pair => obtain ⟨tag,_⟩ := pair; cases tag <;> rfl

end JsProof.Flow.OptionalChain
