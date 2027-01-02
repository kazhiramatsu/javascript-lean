import FlowClassRegExpUnicodeRowsStep

/-! Compile each pattern independently of its queries. Failed
    compilation blocks the group before any literal allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeRows.GroupFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Values (Text)
open RegExpCursor (Context create)
open RegExpUnicodeExec.ExecFlow (row row_iff invoked_iff all_effect checked_all)
variable {c : Context} {h t : World}

open RegExpCursor.CursorFlow (launch launched)

def build (source : Text) : Code RegExpCore.Code :=
  fetch (RegExpCodePoint.compile source [117]) fun
  | .full code => .done code
  | .folding _ => .blocked "expected a full Unicode pattern"

theorem built_iff {source code} :
    Runs machine (build source) h code t ↔ Compiled source code ∧ t = h := by
  constructor
  · intro ok
    rw [build] at ok
    cases parsed : RegExpCodePoint.compile source [117] with
    | none => rw [parsed] at ok; cases ok
    | some rule =>
      rw [parsed] at ok
      cases rule <;> cases ok
      exact ⟨compiled (by rw [RegExpUnicodeRows.compile,parsed];rfl),rfl⟩
  rintro ⟨valid,rfl⟩
  rw [build,valid.parsed]
  exact .done

def executeGroup (g : Group) : Code Unit :=
  (build g.source).bind fun code =>
    launch ⟨code,[117]⟩ fun c => Flow.Series.compile (query c) g.queries

def GroupTrace (g : Group) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (executeGroup g) initial) (Flow.VM.start (.done ()) t)

theorem group_iff {g} :
    GroupTrace g t ↔ ∃ code, Compiled g.source code ∧
      let pair := create ⟨code,[117]⟩ initial
      Sequence pair.1 pair.2 g.queries t := by
  rw [GroupTrace,Flow.VM.execution_iff,executeGroup,Runs.bind_iff]
  constructor
  · rintro ⟨code,_,created,rest⟩
    obtain ⟨parsed,rfl⟩ := built_iff.mp created
    exact ⟨code,parsed,Flow.VM.execution_iff.mpr
      (launched.mp (Flow.VM.execution_iff.mpr rest))⟩
  rintro ⟨code,parsed,rest⟩
  exact ⟨_,_,built_iff.mpr ⟨parsed,rfl⟩,Flow.VM.execution_iff.mp
    (launched.mpr (Flow.VM.execution_iff.mp rest))⟩

theorem returned_iff {g} : GroupTrace g t ↔ execute g = some t := by
  rw [group_iff]
  constructor
  · rintro ⟨code,form,ran⟩
    apply Assign.bind_some_iff.mpr
    refine ⟨code,?_,?_⟩
    · rw [RegExpUnicodeRows.compile,form.parsed];rfl
    dsimp only
    have ok := calls_iff.mp ran
    generalize create ⟨code,[117]⟩ initial = pair at ok ⊢
    cases pair
    exact ok
  intro ok
  obtain ⟨code,compiledOK,run⟩ := Assign.bind_some_iff.mp ok
  refine ⟨code,compiled compiledOK,calls_iff.mpr ?_⟩
  dsimp only at run
  generalize create ⟨code,[117]⟩ initial = pair at run ⊢
  cases pair
  exact run

theorem passed_iff {g : Group} : (∃ t, GroupTrace g t) ↔ g.Passed := by
  constructor
  · rintro ⟨_,ran⟩
    rw [group_iff] at ran
    obtain ⟨code,form,rows⟩ := ran
    have init := RegExpCursor.allocated ⟨code,[117]⟩ initial
    refine ⟨code,form,?_⟩
    generalize create ⟨code,[117]⟩ initial = pair at init rows ⊢
    cases pair
    exact ⟨init.1,init.2.1,init.2.2,_,sequence_iff.mp rows⟩
  rintro ⟨code,form,executed⟩
  have turn : ∀ (c : Context) (h : World), (∃ t, Calls c h g.queries t) →
      ∃ t, Sequence c h g.queries t :=
    fun _ _ ⟨t,ok⟩ => ⟨t,sequence_iff.mpr ok⟩
  have rows : ∃ t, Sequence (create ⟨code,[117]⟩ initial).1
      (create ⟨code,[117]⟩ initial).2 g.queries t := by
    generalize create ⟨code,[117]⟩ initial = pair at executed ⊢
    cases pair
    exact turn _ _ executed.2.2.2
  obtain ⟨t,ran⟩ := rows
  exact ⟨t,group_iff.mpr ⟨code,form,ran⟩⟩

end JsProof.Test262.RegExpUnicodeRows.GroupFlow
