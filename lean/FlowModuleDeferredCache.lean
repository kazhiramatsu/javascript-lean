import FlowEffect
import Test262ModuleDeferred

/-!
One request runs a deferred module's body. An existing completion,
including an exception identity, never requires a new permission.
A caller can replace the body by any implementation satisfying its
contract on the first call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredComposition
open ModuleDeferred (Cell Body Action Linked)
open Flow (Plan Runs)
open Flow.Effect (onSuccess)

abbrev Outcome (E : Type) := Except E Unit
abbrev Machine (S E : Type) := Flow.System (Cell S E) Unit (Outcome E)
abbrev Program (S E A : Type) := Plan (Cell S E) Unit (Outcome E) A

variable {S E : Type}

def force : Program S E (Outcome E) :=
  .read fun c =>
    match c.cached with
    | some answer => .done answer
    | none =>
      (Plan.send ()).bind fun answer =>
        .read fun t => .write {t with cached := some answer} (.done answer)

def Handles (sys : Machine S E) (body : Body S E) : Prop :=
  ∀ s result t, Runs sys (.send ()) ⟨s,none⟩ result t ↔
    body s = (result,t.state) ∧ t.cached = none

def expand (body : Body S E) : Flow.Expansion (Cell S E) Unit (Outcome E) :=
  fun _ => .read fun c =>
    let (answer,state) := body c.state
    .write ⟨state,none⟩ (.done answer)

def guarded (body : Body S E) : Machine S E := ⟨expand body,fun _ c => c.cached = none⟩

theorem expansion_iff (body : Body S E) (permit : Unit → Cell S E → Prop)
    (ready : ∀ s, permit () ⟨s,none⟩) : Handles ⟨expand body,permit⟩ body := by
  intro s result t
  rw [Flow.Runs.send_iff,and_iff_right (ready s)]
  change Runs _ (.read _) _ _ _ ↔ _
  rw [Flow.Runs.read_iff]
  obtain ⟨u,cached⟩ := t
  dsimp only
  rcases body s with ⟨v,x⟩
  rw [Flow.Runs.write_iff,Flow.Runs.done_iff]
  constructor
  · rintro ⟨rfl,h⟩
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩
    cases h
    exact ⟨rfl,rfl⟩

theorem handles (body : Body S E) : Handles (Flow.plain (expand body)) body :=
  expansion_iff body _ (fun _ => trivial)

theorem guarded_handles (body : Body S E) : Handles (guarded body) body :=
  expansion_iff body _ (fun _ => rfl)

variable {sys : Machine S E} {c d : Cell S E} {body : Body S E} {result : Outcome E}

theorem force_iff (impl : Handles sys body) :
    Runs sys force c result d ↔ ModuleDeferred.evaluate body c = (result,d) := by
  rw [force,Flow.Runs.read_iff]
  obtain ⟨s,_|saved⟩ := c
  · change Runs sys ((Plan.send ()).bind _) _ _ _ ↔ _
    rw [Flow.Runs.bind_iff,ModuleDeferred.evaluate]
    dsimp only
    constructor
    · rintro ⟨r,u,called,exit⟩
      obtain ⟨ran,_⟩ := (impl s r u).mp called
      rw [Flow.Runs.read_iff,Flow.Runs.write_iff] at exit
      cases exit
      rw [ran]
    · rcases eq : body s with ⟨x,t⟩
      intro h
      cases h
      exact ⟨x,⟨t,none⟩,(impl _ _ _).mpr ⟨eq,rfl⟩,.read (.write .done)⟩
  · exact Flow.Runs.done_iff.trans (Prod.mk.injEq _ _ _ _).symm.to_iff

theorem force_trace :
    Flow.VM.Trace (expand body) (Flow.VM.start force c) (Flow.VM.start (.done result) d) ↔
      ModuleDeferred.evaluate body c = (result,d) :=
  Flow.VM.execution_iff.trans (force_iff (handles body))

theorem saved (h : Runs sys force c result d) :
    d.cached = some result ∧
    ∀ (other : Machine S E) (s : S),
      Runs other force {d with state := s} result {d with state := s} := by
  have eq : d.cached = some result := by
    rw [force,Flow.Runs.read_iff] at h
    cases answer : c.cached with
    | some v =>
      rw [answer] at h
      cases h
      exact answer
    | none =>
      rw [answer] at h
      obtain ⟨x,t,_,last⟩ := Flow.Runs.bind_iff.mp h
      rw [Flow.Runs.read_iff,Flow.Runs.write_iff] at last
      cases last
      rfl
  refine ⟨eq,?_⟩
  intro other s
  rw [force,Flow.Runs.read_iff]
  dsimp only
  rw [eq]
  exact .done

end JsProof.Test262.ModuleDeferredComposition
