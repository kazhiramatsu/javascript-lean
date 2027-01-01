import JSiteComposition

/-!
The same list machine as JComposition, restricted to states whose every
pending judgment is defined. Expansion checks all newly posted children,
even if execution of a later child would never be reached. The invariant
also holds for unfinished runs and for the reflexive transition.
-/
namespace JsProof.JSCert.Typed.Inspection
open Concrete
set_option Elab.async false
set_option backward.match.sparseCases false

def Valid (xs : List Judgment) := ∀ j ∈ xs, defined j = true

structure Step (cfg : Input) (p : Needs) (xs ys : List Judgment) : Prop where
  before : Valid xs
  after : Valid ys
  raw : Execution.Step cfg p xs ys

inductive Steps (cfg : Input) (p : Needs) : List Judgment → List Judgment → Prop where
  | refl : Valid xs → Steps cfg p xs xs
  | next : Step cfg p xs ys → Steps cfg p ys zs → Steps cfg p xs zs

variable {cfg : Input} {p : Needs} {g : Judgment} {xs ys zs rest : List Judgment}

theorem Valid.cons (hg : defined g = true) (tail : Valid rest) : Valid (g :: rest) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl|h
  · exact hg
  · exact tail _ h

theorem Valid.append (hx : Valid xs) (hy : Valid ys) : Valid (xs ++ ys) := by
  intro x mem
  rcases List.mem_append.mp mem with h | h
  · exact hx _ h
  · exact hy _ h

theorem valid_nil : Valid [] := by simp [Valid]

theorem Step.supply (ok : defined g = true) (tail : Valid rest) (hit : p g) :
    Step cfg p (g :: rest) rest :=
  ⟨.cons ok tail,tail,.supply hit⟩

theorem Step.expand (ok : defined g = true) (tail : Valid rest)
    (rule : Execution.Applies cfg g xs) (ready : Valid xs) :
    Step cfg p (g :: rest) (xs ++ rest) :=
  ⟨.cons ok tail,ready.append tail,.expand rule⟩

theorem checked_step :
    Step cfg p xs ys ↔ Valid xs ∧ Valid ys ∧ Execution.Step cfg p xs ys :=
  ⟨fun h => ⟨h.before,h.after,h.raw⟩,fun ⟨a,b,r⟩ => ⟨a,b,r⟩⟩

theorem Steps.before (d : Steps cfg p xs ys) : Valid xs := by
  cases d with
  | refl ok => exact ok
  | next step _ => exact step.before

theorem Steps.after (d : Steps cfg p xs ys) : Valid ys := by
  induction d with
  | refl ok => exact ok
  | next _ _ ih => exact ih

theorem Steps.raw (d : Steps cfg p xs ys) : Execution.Steps cfg p xs ys := by
  induction d with
  | refl _ => exact .refl
  | next step _ ih => exact .next step.raw ih

theorem Steps.trans (left : Steps cfg p xs ys) (right : Steps cfg p ys zs) :
    Steps cfg p xs zs := by
  induction left with
  | refl _ => exact right
  | next step _ ih => exact .next step (ih right)

theorem Step.back (h : Step cfg p xs ys) (after : ∀ j ∈ ys, Open cfg p j) :
    ∀ j ∈ xs, Open cfg p j := by
  obtain ⟨ready,_,rule⟩ := h
  cases rule with
  | supply hit =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact .hole (ready _ (.head _)) hit
    · exact after _ mem
  | expand rule =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact .infer (ready _ (.head _)) rule (fun a ha => after _ (List.mem_append_left _ ha))
    · exact after _ (List.mem_append_right _ mem)

theorem Steps.back (h : Steps cfg p xs ys) (after : ∀ j ∈ ys, Open cfg p j) :
    ∀ j ∈ xs, Open cfg p j := by
  induction h with
  | refl _ => exact after
  | next step _ ih => exact step.back (ih after)

theorem Open.schedule (h : Open cfg p g) (rest : List Judgment) (ok : Valid rest) :
    Steps cfg p (g :: rest) rest := by
  induction h generalizing rest with
  | hole good hit => exact .next (.supply good ok hit) (.refl ok)
  | @infer g children good rule sub ih =>
    have valid : Valid children := fun j mem => (sub j mem).definedGoal
    refine .next (.expand good ok rule valid) ?_
    clear rule sub
    induction children with
    | nil => exact .refl ok
    | cons child more tail =>
      have restValid : Valid more := fun j m => valid j (.tail _ m)
      exact (ih child (.head _) _ (restValid.append ok)).trans
        (tail (fun j hj => ih j (.tail _ hj)) restValid)

theorem schedule_many (all : ∀ j ∈ xs, Open cfg p j) (tail : Valid rest) :
    Steps cfg p (xs ++ rest) rest := by
  induction xs with
  | nil => exact .refl tail
  | cons x xs ih =>
    have sub : ∀ j ∈ xs, Open cfg p j := fun j h => all j (.tail _ h)
    have ok : Valid xs := fun j h => (sub j h).definedGoal
    exact ((all x (.head _)).schedule _ (ok.append tail)).trans (ih sub)

/-- The pending suffix need not itself be provable. A head-first run
which restores that suffix must have discharged every preceding goal. -/
theorem Steps.prefix (d : Steps cfg p xs ys) (front : List Judgment)
    (eq : xs = front ++ ys) : ∀ j ∈ front, Open cfg p j := by
  induction d generalizing front with
  | refl =>
    have len := congrArg List.length eq
    rw [List.length_append] at len
    have empty : front = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty]
  | next step _ ih =>
    cases front with
    | nil => simp
    | cons x more =>
      obtain ⟨ok,_,r⟩ := step
      cases r with
      | supply hit =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        intro j mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact .hole (ok _ (.head _)) hit
        · exact ih more rfl _ tail
      | @expand head children tail rule =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        have all := ih (children ++ more) (by rw [List.append_assoc]; rfl)
        intro j mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact .infer (ok _ (.head _)) rule (fun a h => all _ (List.mem_append_left _ h))
        · exact all _ (List.mem_append_right _ tail)

theorem prefix_iff :
    Steps cfg p (xs ++ rest) rest ↔ (∀ j ∈ xs, Open cfg p j) ∧ Valid rest :=
  ⟨fun d => ⟨d.prefix xs rfl,d.after⟩,fun ⟨all,ok⟩ => schedule_many all ok⟩

theorem schedule_iff : Steps cfg p [g] [] ↔ Open cfg p g := by
  constructor
  · exact fun h => h.back (by simp) g (by simp)
  · exact fun h => h.schedule [] valid_nil

theorem closed_machine_iff :
    Steps cfg (fun _ => False) [g] [] ↔ Certified cfg g :=
  schedule_iff.trans Open.close_iff

theorem closed_many_iff :
    Steps cfg (fun _ => False) xs [] ↔ ∀ j ∈ xs, Certified cfg j := by
  simpa only [List.append_nil,Open.close_iff,valid_nil,and_true] using
    (prefix_iff (cfg:=cfg) (p:=fun _ => False) (xs:=xs) (rest:=[]))

theorem closed_projects (d : Steps cfg (fun _ => False) [g] []) :
    Execution.Steps cfg (fun _ => False) [g] [] ∧ Execution.Derives cfg g ∧ defined g = true :=
  ⟨d.raw,Execution.closed_machine_iff.mp d.raw,d.before g (.head _)⟩

theorem raw_or_first_fault :
    Execution.Steps cfg (fun _ => False) [g] [] ↔
      Steps cfg (fun _ => False) [g] [] ∨ ∃ q, FirstFault (Execution.Applies cfg) g q := by
  rw [Execution.closed_machine_iff,closed_machine_iff,execution_split]

end JsProof.JSCert.Typed.Inspection
