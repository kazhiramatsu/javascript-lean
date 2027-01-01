import JExecution

/-!
Composing derivations across all five ES5 judgments.

A hole is an explicit *whole judgment*. It contains any post-store, reply
type, execution context and completion. Replacing it cannot exchange the
post-store for an arbitrary one. A closed proof has no holes and is exactly
a finite derivation. No lemma in this module asserts totality of the rules.
-/
namespace JsProof.JSCert.Typed.Execution
open Concrete
set_option Elab.async false
set_option backward.match.sparseCases false

abbrev Needs := Judgment → Prop

inductive Open (cfg : Input) (need : Needs) : Judgment → Prop where
  | hole : need g → Open cfg need g
  | infer : Applies cfg g xs → (∀ x ∈ xs, Open cfg need x) → Open cfg need g

variable {cfg : Input} {p q : Needs} {g x y : Judgment}

namespace Open

theorem discharge (h : Open cfg p g) (supply : ∀ x, p x → Derives cfg x) :
    Derives cfg g := by
  induction h with
  | hole hit => exact supply _ hit
  | infer rule _ ih => exact .infer rule ih

theorem embed (h : Derives cfg g) : Open cfg p g := by
  induction h with
  | infer rule _ ih => exact .infer rule ih

/-- Substitute independently proved components. The supplier may itself
be open. The new interface is exactly the set of holes it reports. -/
theorem plug (h : Open cfg p g) (supply : ∀ x, p x → Open cfg q x) :
    Open cfg q g := by
  induction h with
  | hole hit => exact supply _ hit
  | infer rule _ ih => exact .infer rule ih

theorem weaken (h : Open cfg p g) (more : ∀ x, p x → q x) :
    Open cfg q g := h.plug (fun x hx => .hole (more x hx))

theorem close_iff : Open cfg (fun _ => False) g ↔ Derives cfg g :=
  ⟨fun h => h.discharge (fun _ f => f.elim), embed⟩

theorem cut (use : Open cfg (fun j => j = x ∨ p j) g)
    (component : Open cfg p x) : Open cfg p g := by
  apply use.plug
  rintro a (rfl|hit)
  · exact component
  · exact .hole hit

/-- A family of components may depend on each other at smaller ranks.
The rank may depend on the complete input, including its store. -/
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
    apply (body i h).plug
    rintro _ (hp|⟨j,hj,lt,rfl⟩)
    · exact .hole hp
    · exact ih _ (eq ▸ lt) _ rfl hj

end Open

/-- Existentially hide the result of a component. A continuation receives
both the postcondition and a hole for exactly the judgment it consumed. -/
def Establishes {α : Type} (cfg : Input) (need : Needs) (task : α → Judgment)
    (post : α → Prop) : Prop :=
  ∃ a, Open cfg need (task a) ∧ post a

variable {α β : Type} {task : α → Judgment} {goal : β → Judgment}
  {post : α → Prop} {finish : β → Prop}

theorem Establishes.bind (left : Establishes cfg p task post)
    (right : ∀ a, post a → Establishes cfg (fun j => j = task a ∨ p j) goal finish) :
    Establishes cfg p goal finish := by
  obtain ⟨a,run,after⟩ := left
  obtain ⟨b,component,result⟩ := right a after
  exact ⟨b,component.cut run,result⟩

theorem Establishes.discharge (h : Establishes cfg p task post)
    (supply : ∀ x, p x → Derives cfg x) :
    ∃ a, Derives cfg (task a) ∧ post a := by
  obtain ⟨a,run,after⟩ := h
  exact ⟨a,run.discharge supply,after⟩

/- A small-step proof machine. The head is the next obligation. Children
are prepended in source order, followed by the exact pending tail. A
backward search can get stuck or diverge. This is a machine for checking
proofs and makes no progress claim for JavaScript execution. -/
inductive Step (cfg : Input) (p : Needs) : List Judgment → List Judgment → Prop where
  | supply : p head → Step cfg p (head :: rest) rest
  | expand : Applies cfg head children → Step cfg p (head :: rest) (children ++ rest)

inductive Steps (cfg : Input) (p : Needs) : List Judgment → List Judgment → Prop where
  | refl : Steps cfg p xs xs
  | next : Step cfg p xs ys → Steps cfg p ys zs → Steps cfg p xs zs

variable {xs ys zs : List Judgment}

theorem Steps.trans (left : Steps cfg p xs ys) (right : Steps cfg p ys zs) :
    Steps cfg p xs zs := by
  induction left with
  | refl => exact right
  | next step _ ih => exact .next step (ih right)

theorem Open.schedule (h : Open cfg p g) (rest : List Judgment) :
    Steps cfg p (g :: rest) rest := by
  induction h generalizing rest with
  | hole hit => exact .next (.supply hit) .refl
  | @infer g children rule sub ih =>
    refine .next (.expand rule) ?_
    clear rule sub
    induction children with
    | nil => exact .refl
    | cons child more tail =>
      exact (ih child (by simp) _).trans
        (tail (fun j hj => ih j (List.mem_cons_of_mem _ hj)))

theorem Step.back (h : Step cfg p xs ys) (after : ∀ j ∈ ys, Open cfg p j) :
    ∀ j ∈ xs, Open cfg p j := by
  cases h with
  | supply hit =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact .hole hit
    · exact after _ mem
  | expand rule =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact .infer rule (fun a ha => after _ (List.mem_append_left _ ha))
    · exact after _ (List.mem_append_right _ mem)

theorem Steps.back (h : Steps cfg p xs ys) (after : ∀ j ∈ ys, Open cfg p j) :
    ∀ j ∈ xs, Open cfg p j := by
  induction h with
  | refl => exact after
  | next step _ ih => exact step.back (ih after)

theorem schedule_iff : Steps cfg p [g] [] ↔ Open cfg p g := by
  constructor
  · exact fun h => h.back (by simp) g (by simp)
  · exact fun h => h.schedule []

theorem closed_machine_iff :
    Steps cfg (fun _ => False) [g] [] ↔ Derives cfg g :=
  schedule_iff.trans Open.close_iff

end JsProof.JSCert.Typed.Execution
