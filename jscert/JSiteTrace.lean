import JTChecks
import JExecution

/-!
Audit the visible judgment at each node of a finite derivation. A bad
path contains a full derivation of every sibling and stops at the first
undefined judgment on its branch. This does not inspect scratch values
of individual side conditions, nor does it require a deterministic rule.
-/
namespace JsProof.JSCert.Typed.Inspection
open Concrete
set_option Elab.async false
set_option backward.match.sparseCases false

abbrev Rules := Judgment → List Judgment → Prop

inductive Tree (a : Rules) (test : Judgment → Prop) : Judgment → Prop where
  | infer : test g → a g xs → (∀ x ∈ xs, Tree a test x) → Tree a test g

abbrev Run (a : Rules) := Tree a (fun _ => True)
abbrev CleanTree (a : Rules) := Tree a (fun x => defined x = true)
abbrev Certified (cfg : Input) := CleanTree (Execution.Applies cfg)

inductive FirstFault (a : Rules) : Judgment → Judgment → Prop where
  | here : Run a g → defined g = false → FirstFault a g g
  | child : defined g = true → a g xs → (∀ x ∈ xs, Run a x) →
      x ∈ xs → FirstFault a x q → FirstFault a g q

variable {a : Rules} {g q : Judgment} {cfg : Input}

theorem forget (d : CleanTree a g) : Run a g := by
  induction d with
  | infer _ r _ children => exact .infer trivial r children

theorem visible (d : CleanTree a g) : defined g = true := by
  cases d with
  | infer h _ _ => exact h

theorem focus (bad : FirstFault a g q) :
    Run a g ∧ Run a q ∧ defined q = false := by
  induction bad with
  | here run e => exact ⟨run,run,e⟩
  | child _ r all _ _ ih => exact ⟨.infer trivial r all,ih.2⟩

theorem below (bad : FirstFault a g q) (ok : defined g = true) :
    ∃ xs, a g xs ∧ (∀ x ∈ xs, Run a x) ∧ ∃ x ∈ xs, FirstFault a x q := by
  cases bad with
  | here _ h => simp [h] at ok
  | child _ rule ds mem bad => exact ⟨_,rule,ds,_,mem,bad⟩

theorem select (xs : List Judgment)
    (each : ∀ x ∈ xs, CleanTree a x ∨ ∃ q, FirstFault a x q) :
    (∀ x ∈ xs, CleanTree a x) ∨ ∃ x ∈ xs, ∃ q, FirstFault a x q := by
  induction xs with
  | nil => exact .inl (by simp)
  | cons x xs ih =>
    rcases each x (.head _) with ok | bad
    · rcases ih (fun y h => each y (.tail _ h)) with good | ⟨y,mem,bad⟩
      · left
        intro y h
        rcases List.mem_cons.mp h with rfl | b
        · exact ok
        · exact good y b
      · exact .inr ⟨y,.tail _ mem,bad⟩
    · exact .inr ⟨x,.head _,bad⟩

/-- The disjunction describes existence. Distinct rule choices are allowed. -/
theorem split (a : Rules) (g : Judgment) :
    Run a g ↔ CleanTree a g ∨ ∃ q, FirstFault a g q := by
  constructor
  · intro d
    induction d with
    | @infer g xs _ rule all children =>
      cases ok : defined g with
      | false => exact .inr ⟨_,.here (.infer trivial rule all) ok⟩
      | true =>
        rcases select xs children with good | ⟨_,mem,q,bad⟩
        · exact .inl (.infer ok rule good)
        · exact .inr ⟨q,.child ok rule all mem bad⟩
  · rintro (ok | ⟨_,bad⟩)
    · exact forget ok
    · exact (focus bad).1

theorem typed (cfg : Input) (g : Judgment) :
    Derives cfg g ↔ Run (Applies cfg) g := by
  constructor
  · intro d
    induction d with
    | infer r _ ih => exact .infer trivial r ih
  · intro t
    induction t with
    | infer _ r _ ih => exact .infer r ih

theorem checked (cfg : Input) (g : Judgment) :
    Checked cfg g ↔ CleanTree (Applies cfg) g := by
  constructor <;> intro d <;> induction d with
  | infer ok r _ ih => exact .infer ok r ih

theorem executed (cfg : Input) (g : Judgment) :
    Execution.Derives cfg g ↔ Run (Execution.Applies cfg) g := by
  constructor
  · intro d
    induction d with
    | infer r _ ih => exact .infer trivial r ih
  · intro t
    induction t with
    | infer _ r _ ih => exact .infer r ih

theorem reference_split (cfg : Input) (g : Judgment) :
    Derives cfg g ↔ Checked cfg g ∨ ∃ q, FirstFault (Applies cfg) g q := by
  rw [typed,checked,split]

theorem execution_split (cfg : Input) (g : Judgment) :
    Execution.Derives cfg g ↔ Certified cfg g ∨ ∃ q, FirstFault (Execution.Applies cfg) g q := by
  rw [executed,split]

theorem certify (d : Certified cfg g) : Execution.Derives cfg g ∧ defined g = true :=
  ⟨(executed cfg g).mpr (forget d),visible d⟩

end JsProof.JSCert.Typed.Inspection
