import FlowUpdates
import FlowProxyReflect

/-!
Relate a single Flow action to the Test262 object outcome at its actual
input. Undefined profile computations require the absence of a finite
run. A thrown value and its post-heap are preserved together. Sequential
composition only needs the second correspondence after a normal first
step, at the heap it actually returned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Outcome Completion)

variable {A B : Type} {sys : Machine} {s t : World} {p : Action A}
  {q : Option (Outcome Slots A)} {k : A → Action B}
  {next : A → Heap → Option (Outcome Slots B)} {out : Exit A}

def Agrees (sys : Machine) (p : Action A) (s : World) : Option (Outcome Slots A) → Prop
  | none => ∀ r u, ¬Runs sys p s r u
  | some (a,h) => Runs sys p s (lift a) {s with heap := h}

theorem Agrees.iff (matchStep : Agrees sys p s q) :
    Runs sys p s out t ↔ ∃ a h, q = some (a,h) ∧ out = lift a ∧ t = {s with heap := h} := by
  cases q with
  | none =>
    constructor
    · intro ran; exact False.elim (matchStep out t ran)
    · rintro ⟨_,_,bad,_⟩; cases bad
  | some pair =>
    obtain ⟨a,h⟩ := pair
    constructor
    · intro ran
      exact ⟨a,h,rfl,ran.deterministic matchStep⟩
    · rintro ⟨_,_,eq,rfl,rfl⟩; cases eq; exact matchStep

theorem Agrees.read {f : World → Action A} (step : Agrees sys (f s) s q) :
    Agrees sys (.read f) s q := by
  cases q with
  | none => exact fun _ _ ran => step _ _ (Runs.read_iff.mp ran)
  | some pair => obtain ⟨a,h⟩ := pair; exact Runs.read step

theorem Agrees.chain (first : Agrees sys p s q)
    (rest : ∀ x h, q = some (.normal x,h) →
      Agrees sys (k x) {s with heap := h} (next x h)) :
    Agrees sys (Act.bind p k) s (q.bind fun o => o.bind next) := by
  cases q with
  | none =>
    intro r t ran
    obtain ⟨a,h,left,_⟩ := Runs.bind_iff.mp ran
    exact first a h left
  | some pair =>
    obtain ⟨a,h⟩ := pair
    change Runs sys p s (lift a) {s with heap := h} at first
    cases a with
    | typeError => exact Runs.aborted first
    | throwValue => exact Runs.aborted first
    | normal x =>
      change Agrees sys _ _ (next x h)
      have after := rest x h rfl
      cases eq : next x h with
      | some pair =>
        obtain ⟨b,u⟩ := pair
        rw [eq] at after
        exact first.thenDo after
      | none =>
        rw [eq] at after
        intro r t ran
        obtain ⟨_,_,left,right⟩ := Runs.bind_iff.mp ran
        obtain ⟨rfl,rfl⟩ := left.deterministic first
        exact after _ _ right

theorem Agrees.stops (why : String) :
    Agrees (A := A) sys (.blocked why) s none := by
  intro _ _ ran
  cases ran

end JsProof.Flow.Proxy
