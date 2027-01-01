import JComposition
import JSiteTrace

/-!
Open derivations over the revised ES5 relation. Every node, including
an interface hole, must be a defined whole judgment. In particular a
supplier may not fill an unfinished result with a different store or
completion. This interface checks representation faults in judgments.
It says nothing by itself about allocation invariants, side conditions
that ignore an internal error, or progress.
-/
namespace JsProof.JSCert.Typed.Inspection
open Concrete
set_option Elab.async false
set_option backward.match.sparseCases false

abbrev Needs := Execution.Needs

inductive Open (cfg : Input) (need : Needs) : Judgment → Prop where
  | hole : defined g = true → need g → Open cfg need g
  | infer : defined g = true → Execution.Applies cfg g xs →
      (∀ x ∈ xs, Open cfg need x) → Open cfg need g

variable {cfg : Input} {p q : Needs} {g x y : Judgment}

namespace Open

theorem definedGoal (h : Open cfg p g) : defined g = true := by
  cases h with
  | hole ok _ | infer ok _ _ => exact ok

theorem raw (h : Open cfg p g) : Execution.Open cfg p g := by
  induction h with
  | hole _ hit => exact .hole hit
  | infer _ rule _ ih => exact .infer rule ih

theorem embed (h : Certified cfg g) : Open cfg p g := by
  induction h with
  | infer ok rule _ ih => exact .infer ok rule ih

theorem leaf (ok : defined g = true) (r : Execution.Applies cfg g []) : Open cfg p g :=
  .infer ok r (by simp)

theorem one (ok : defined g = true) (r : Execution.Applies cfg g [x])
    (a : Open cfg p x) : Open cfg p g :=
  .infer ok r (by simpa using a)

theorem two (ok : defined g = true) (r : Execution.Applies cfg g [x,y])
    (a : Open cfg p x) (b : Open cfg p y) : Open cfg p g :=
  .infer ok r (by simpa using And.intro a b)

/-- A supplier is invoked only with a defined obligation. -/
theorem plugDefined (h : Open cfg p g)
    (supply : ∀ x, defined x = true → p x → Open cfg q x) : Open cfg q g := by
  induction h with
  | hole ok hit => exact supply _ ok hit
  | infer ok rule _ ih => exact .infer ok rule ih

theorem plug (h : Open cfg p g) (supply : ∀ x, p x → Open cfg q x) :
    Open cfg q g :=
  h.plugDefined (fun x _ hit => supply x hit)

theorem weaken (h : Open cfg p g) (more : ∀ x, p x → q x) :
    Open cfg q g :=
  h.plugDefined (fun x ok hit => .hole ok (more x hit))

theorem restrict (h : Open cfg p g) : Open cfg (fun j => defined j = true ∧ p j) g :=
  h.plugDefined (fun _ ok hit => .hole ok ⟨ok,hit⟩)

/-- Composition projects to ordinary plug, retaining the precise interface
even if some members of the supplied predicate are not defined. -/
theorem plug_raw (h : Open cfg p g)
    (supply : ∀ x, defined x = true → p x → Open cfg q x) : Execution.Open cfg q g :=
  h.restrict.raw.plug (fun x hit => (supply x hit.1 hit.2).raw)

theorem cut (use : Open cfg (fun j => j = x ∨ p j) g)
    (component : Open cfg p x) : Open cfg p g := by
  apply use.plugDefined
  rintro a ok (rfl | hit)
  · exact component
  · exact .hole ok hit

theorem dischargeDefined (h : Open cfg p g)
    (supply : ∀ x, defined x = true → p x → Certified cfg x) : Certified cfg g := by
  induction h with
  | hole ok hit => exact supply _ ok hit
  | infer ok rule _ ih => exact .infer ok rule ih

theorem discharge (h : Open cfg p g) (supply : ∀ x, p x → Certified cfg x) :
    Certified cfg g :=
  h.dischargeDefined (fun x _ hit => supply x hit)

theorem close_iff : Open cfg (fun _ => False) g ↔ Certified cfg g :=
  ⟨fun h => h.discharge (fun _ f => f.elim), embed⟩

theorem recursion {ι : Type} {ok : ι → Prop} {goal : ι → Judgment}
    (rank : ι → Nat)
    (body : ∀ i, ok i →
      Open cfg (fun x => p x ∨ ∃ j, ok j ∧ rank j < rank i ∧ goal j = x) (goal i)) :
    ∀ i, ok i → Open cfg p (goal i) := by
  suffices ∀ n i, rank i = n → ok i → Open cfg p (goal i) from
    fun i h => this _ i rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i eq h
    apply (body i h).plugDefined
    rintro _ good (hp | ⟨j,hj,lt,rfl⟩)
    · exact .hole good hp
    · exact ih _ (eq ▸ lt) _ rfl hj

end Open

def Establishes {α : Type} (cfg : Input) (need : Needs) (task : α → Judgment)
    (post : α → Prop) : Prop :=
  ∃ a, Open cfg need (task a) ∧ post a

variable {α β : Type} {task : α → Judgment} {goal : β → Judgment}
  {post : α → Prop} {finish : β → Prop}

theorem Establishes.raw (h : Establishes cfg p task post) :
    Execution.Establishes cfg p task post := by
  obtain ⟨a,d,p⟩ := h
  exact ⟨a,d.raw,p⟩

theorem Establishes.bindDefined (left : Establishes cfg p task post)
    (right : ∀ a, defined (task a) = true → post a →
      Establishes cfg (fun j => j = task a ∨ p j) goal finish) :
    Establishes cfg p goal finish := by
  obtain ⟨a,run,after⟩ := left
  obtain ⟨b,component,result⟩ := right a run.definedGoal after
  exact ⟨b,component.cut run,result⟩

theorem Establishes.bind (left : Establishes cfg p task post)
    (right : ∀ a, post a → Establishes cfg (fun j => j = task a ∨ p j) goal finish) :
    Establishes cfg p goal finish :=
  left.bindDefined (fun a _ => right a)

theorem Establishes.discharge (h : Establishes cfg p task post)
    (supply : ∀ x, p x → Certified cfg x) :
    ∃ a, Certified cfg (task a) ∧ post a := by
  obtain ⟨a,run,after⟩ := h
  exact ⟨a,run.discharge supply,after⟩

theorem Establishes.closed_iff :
    Establishes cfg (fun _ => False) task post ↔ ∃ a, Certified cfg (task a) ∧ post a := by
  simp only [Establishes,Open.close_iff]

end JsProof.JSCert.Typed.Inspection
