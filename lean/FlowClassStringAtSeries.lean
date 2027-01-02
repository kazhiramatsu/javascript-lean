import FlowClassStringAtRow

/-! Each closed test gets its own expression heap from the immutable initial world, matching the original independent rows. The private effects are retained by the isolated subtrace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAtPrimitive.AtFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringFunctionText (start fn heap)
open StringCalls.LoopFlow (fixed obtainMethod obtained)
open CallableNumeric (Marked)

def trial (spell : Test → Text) (s : Text) (q : Test) : Code Unit :=
  (Flow.Linear.isolate start (rowPlan (spell q) s q)).bind fun _ => .done ()

theorem trial_iff {spell : Test → Text} {s q h t} (valid : Strings.allowed s = true)
    (mark : Marked (spell q)) :
    Runs machine (trial spell s q) h () t ↔ Test.check s q = true ∧ h = t := by
  rw [trial,Runs.bind_iff,← row_iff valid mark]
  constructor
  · rintro ⟨⟨_,u⟩,_,ran,done⟩
    cases done
    obtain ⟨body,eq⟩ := Flow.Linear.isolate_iff.mp ran
    exact ⟨⟨u,body⟩,eq⟩
  rintro ⟨⟨u,ran⟩,rfl⟩
  exact ⟨((),u),h,Flow.Linear.isolate_iff.mpr ⟨ran,rfl⟩,.done⟩

theorem series_iff {spell : Test → Text} {s qs h t} (valid : Strings.allowed s = true)
    (marks : ∀ q, Marked (spell q)) :
    Runs machine (Flow.Series.compile (trial spell s) qs) h () t ↔
      qs.all (Test.check s) = true ∧ h = t := by
  induction qs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => ⟨rfl,eq⟩,And.right⟩
  | cons q qs ih =>
    rw [Flow.Series.cons,List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨_,ran,tail⟩
      obtain ⟨hit,rfl⟩ := (trial_iff valid (marks q)).mp ran
      obtain ⟨rest,eq⟩ := ih.mp tail
      exact ⟨⟨hit,rest⟩,eq⟩
    rintro ⟨⟨hit,rest⟩,rfl⟩
    exact ⟨_,(trial_iff valid (marks q)).mpr ⟨hit,rfl⟩,ih.mpr ⟨rest,rfl⟩⟩

def program (spell : Test → Text) (p : Program) : Code Unit :=
  (enter p).bind fun _ => Flow.Series.compile (trial spell p.input) p.rows

def Trace (spell : Test → Text) (p : Program) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program spell p) start)
    (Flow.VM.start (.done ()) start)

theorem trace_iff {spell : Test → Text} {p} (marks : ∀ q, Marked (spell q)) :
    Trace spell p ↔ check p = true := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff,check,Bool.and_eq_true]
  constructor
  · rintro ⟨_,t,head,step⟩
    obtain ⟨entered,rfl⟩ := enter_iff.mp head
    exact ⟨entered,((series_iff ((Bool.and_eq_true ..).mp entered).2 marks).mp step).1⟩
  rintro ⟨entered,every⟩
  exact ⟨(),_,enter_iff.mpr ⟨entered,rfl⟩,
    (series_iff ((Bool.and_eq_true ..).mp entered).2 marks).mpr ⟨every,rfl⟩⟩

end JsProof.Test262.StringAtPrimitive.AtFlow
