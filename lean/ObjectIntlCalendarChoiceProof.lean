import ObjectIntlCalendarChoiceSteps

/-!
The successful branch checks every assertion. The failing branch
does not run any suffix operation after the first mismatch. A host
need only agree on calendar membership for queries actually made.
Comparisons are between strings, so includes and SameValue agree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CalendarChoice
open Values (Text)
open Options (ascii)
open Numeral (Catalog Pick)
open Catalogue (supported)
open Language (parts)
open Locales (text)
open NumericAbrupt (Ready Caught)

def Check.Holds (c : Check) := (c.actual ∈ c.expected ↔ c.positive = true)

theorem contains {xs : List Text} {x : Text} :
    xs.any (fun t => decide (t = x)) = true ↔ x ∈ xs := by
  induction xs with
  | nil => constructor <;> intro h <;> cases h
  | cons y ys ih =>
    rw [List.any_cons,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact ⟨fun h => h.imp Eq.symm id,fun h => h.imp Eq.symm id⟩

theorem holds {c : Check} : c.accept = true ↔ c.Holds := by
  rw [Check.accept,decide_eq_true_eq,Check.Holds,← contains]
  suffices both : ∀ b d : Bool, b = d ↔ (b = true ↔ d = true) from both _ _
  intro b d
  constructor
  · intro eq; cases eq; exact Iff.rfl
  · intro h
    cases b with
    | true => exact (h.mp rfl).symm
    | false =>
      cases d with
      | false => rfl
      | true => exact h.mpr rfl

inductive Executes (d : Catalog) (edition : Bool) : State → List Operation → Verdict → Prop
  | done : Executes d edition s [] (.passed s.count)
  | made : Read q →
      (∀ h, English d h q → resolve h edition q = a) →
      Executes d edition (s.add a) ops v →
      Executes d edition s (.make q::ops) v
  | snapshot : (s.objects.drop i).head? = some a →
      (∀ h, Result h a) →
      Executes d edition (s.record a) ops v →
      Executes d edition s (.snapshot i::ops) v
  | rejects : Illegal x → Executes d edition s.done ops v →
      Executes d edition s (.throws x::ops) v
  | equal : t.sees s = some c → Check.Holds c → Executes d edition s.done ops v →
      Executes d edition s (.compare t::ops) v
  | fails : t.sees s = some c → ¬Check.Holds c →
      Executes d edition s (.compare t::ops) (.first s.count c)

theorem executed {d ed s ops v} (ok : run d ed s ops = some v) :
    Executes d ed s ops v := by
  induction ops generalizing s with
  | nil => cases ok; exact .done
  | cons op rest ih =>
    cases op with
    | make q =>
      rw [run] at ok
      split at ok
      next good => exact .made (accessed good) (fun _ h => compatible h ed) (ih ok)
      next => cases ok
    | snapshot i =>
      rw [run] at ok
      split at ok
      next a hit => exact .snapshot hit (fun h => readback h a) (ih ok)
      next => cases ok
    | throws x =>
      rw [run] at ok
      split at ok
      next bad => exact .rejects (illegal bad) (ih ok)
      next => cases ok
    | compare test =>
      rw [run] at ok
      split at ok
      next => cases ok
      next c observed =>
        split at ok
        next yes => exact .equal observed (holds.mp yes) (ih ok)
        next no => cases ok; exact .fails observed (fun ok => no (holds.mpr ok))

end JsProof.Objects.Intl.CalendarChoice
