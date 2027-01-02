import FlowClassStringPatternReplay
import Test262StringPatternLoop

/-! The expected value comes from source constants, the original text,
    its last occurrence relation, or an independent read of the
    expected array. All accepted data reads preserve the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternValues.ValueFlow
open Objects
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPattern (Pattern)
open StringPattern.PatternFlow (call_exact request request_iff)
open RegExpMatch.AccessFlow (load load_effect reads)
open RegExpArray (guardAt)

theorem load_iff {h i k v t} :
    Flow.Runs machine (load i k) h v t ↔ Read h i k v ∧ t = h := by
  rw [reads]
  constructor
  · intro get
    cases RegExpExecReuse.preserved (StringMutation.read_iff.mpr get)
    exact ⟨get,rfl⟩
  rintro ⟨read,rfl⟩
  exact read

theorem read_exact {h i k v} : read h i k = some v ↔ Read h i k v := by
  refine ⟨read_ok,?_⟩
  intro found
  rw [read,StringMutation.read_iff.mpr found]
  rfl

theorem last_iff {s q i} : last s q = some i ↔ Last s q i := by
  refine ⟨last_ok,?_⟩
  rintro ⟨bound,found,latest,_⟩
  exact (Strings.Search.matches_last .nan).mpr ⟨bound,found,latest⟩

def expectation (f : Frame) (i : Nat) : Expected → Code V
  | .constant d => .done (.primitive d)
  | .subject => .done (.primitive (.text f.subject))
  | .array field => fetch f.table fun a => load a.id (field.key i)
  | .last q => fetch (last f.subject q) fun n => .done (.primitive (.number (.ofNat n)))

theorem expected_iff {f i want h v t} :
    Flow.Runs machine (expectation f i want) h v t ↔ ExpectedValue f h i want v ∧ t = h := by
  constructor
  · intro ran
    cases want with
    | constant => cases ran; exact ⟨.fixed,rfl⟩
    | subject => cases ran; exact ⟨.subject,rfl⟩
    | array field =>
      rw [expectation] at ran
      cases eq : f.table with
      | none => rw [eq] at ran; cases ran
      | some a =>
        rw [eq] at ran
        obtain ⟨found,rfl⟩ := load_iff.mp ran
        exact ⟨.array eq found,rfl⟩
    | last q =>
      rw [expectation] at ran
      cases eq : last f.subject q with
      | none => rw [eq] at ran; cases ran
      | some n =>
        rw [eq] at ran
        cases ran
        exact ⟨.last (last_iff.mp eq),rfl⟩
  rintro ⟨proof,rfl⟩
  cases proof with
  | fixed | subject => exact .done
  | array found get => rw [expectation,found]; exact load_iff.mpr ⟨get,rfl⟩
  | last yes => rw [expectation,last_iff.mpr yes]; exact .done

theorem expected_exact {f h i want v} : expected f h i want = some v ↔
    ExpectedValue f h i want v := by
  refine ⟨expected_ok,?_⟩
  intro evidence
  cases evidence with
  | fixed | subject => rfl
  | array found get => rw [expected,found]; exact read_exact.mpr get
  | last yes => rw [expected,last_iff.mpr yes]; rfl

end JsProof.Test262.StringPatternValues.ValueFlow
