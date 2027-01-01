import FlowAsyncDelegateOps

/-! Synchronous object operations retain the entire scheduler state.
    Compose the individual lookups and calls using ordinary Plan.bind. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

variable {A B : Type}

abbrev Effect (A : Type) := Store → Option (A × Store)

def load (f : Effect A) : Code A :=
  .action (fun state => (f state.heap).map fun pair => (pair.1,{state with heap := pair.2}))
    "unsupported delegate operation"

def Models (sys : System) (code : Code A) (f : Effect A) : Prop :=
  ∀ {h s xs a w}, Flow.Runs sys code ⟨h,s,xs⟩ a w ↔
    ∃ t, f h = some (a,t) ∧ w = ⟨t,s,xs⟩

theorem loaded (f : Effect A) : Models sys (load f) f := by
  intro h s xs a w
  rw [load,Flow.Runs.action_iff]
  cases f h with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some pair =>
    obtain ⟨x,t⟩ := pair
    constructor
    · intro eq
      cases eq
      exact ⟨t,rfl,rfl⟩
    · rintro ⟨_,eq,rfl⟩
      cases eq
      rfl

def chain (first : Effect A) (next : A → Effect B) : Effect B := fun h => do
  let (v,t) ← first h
  next v t

theorem Models.bind {code : Code A} {next : A → Code B}
    {f : Effect A} {g : A → Effect B} (a : Models sys code f)
    (b : ∀ v, Models sys (next v) (g v)) :
    Models sys (code.bind next) (chain f g) := by
  intro h s xs result w
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,head,tail⟩
    obtain ⟨_,first,rfl⟩ := a.mp head
    rw [chain,first]
    exact (b _).mp tail
  · rintro ⟨_,full,last⟩
    rw [chain] at full
    obtain ⟨⟨v,u⟩,hit,rest⟩ := AsyncEdge.bind_some full
    exact ⟨v,_,a.mpr ⟨u,hit,rfl⟩,(b v).mpr ⟨_,rest,last⟩⟩

theorem Models.agrees {code : Code A} {f g : Effect A} (a : Models sys code f)
    (eq : ∀ h, f h = g h) : Models sys code g := by
  intro h s xs result w
  rw [a,eq]

def pureStep (v : Option A) : Code A :=
  match v with
  | some result => .done result
  | none => .blocked "unsupported delegate branch"

theorem pure_iff {a : A} {v : Option A} {u : World} :
    Flow.Runs sys (pureStep v) w a u ↔ v = some a ∧ w = u := by
  cases v with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | some =>
    rw [pureStep,Flow.Runs.done_iff,Option.some.injEq]

theorem pure_model (v : Option A) : Models sys (pureStep v)
    (fun h => v.map fun a => (a,h)) := by
  intro h s xs a w
  rw [pure_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,rfl,rfl⟩
  · rintro ⟨_,eq,rfl⟩
    cases v <;> cases eq
    exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.loaded
#print axioms JsProof.Test262.AsyncDelegateComposition.Models.bind
#print axioms JsProof.Test262.AsyncDelegateComposition.Models.agrees
#print axioms JsProof.Test262.AsyncDelegateComposition.pure_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.pure_model
