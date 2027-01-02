import FlowClassRegExpUnicodeRowsRun
import FlowLinearIsolate

/-! Each call to the test helper starts from a fresh realm. Its
    trace witnesses the final heap but does not change the caller's heap. -/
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

def group (g : Group) : Code Unit :=
  (Flow.Linear.isolate initial (executeGroup g)).bind fun _ => .done ()

theorem grouped {g} :
    Runs machine (group g) h () t ↔ g.Passed ∧ t = h := by
  rw [group,Runs.bind_iff,← passed_iff]
  constructor
  · rintro ⟨⟨_,w⟩,_,run,endAt⟩
    obtain ⟨ok,rfl⟩ := Flow.Linear.isolate_iff.mp run
    cases endAt
    exact ⟨⟨w,Flow.VM.execution_iff.mpr ok⟩,rfl⟩
  rintro ⟨⟨w,ran⟩,rfl⟩
  exact ⟨((),w),_,Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,.done⟩

def Trace (h : World) (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile group p) h)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {p} : Trace h p t ↔ Verified p ∧ t = h := by
  rw [Trace,Flow.VM.execution_iff]
  induction p with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact ⟨(fun _ no => by cases no),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq; rfl⟩
  | cons g gs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,head,tail⟩
      obtain ⟨prior,rfl⟩ := grouped.mp head
      obtain ⟨ok,eq⟩ := ih.mp tail
      refine ⟨?_,eq⟩
      intro x member
      cases member with
      | head => exact prior
      | tail _ m => exact ok x m
    rintro ⟨all,eq⟩
    exact ⟨h,grouped.mpr ⟨all g (.head _),rfl⟩,
      ih.mpr ⟨fun a member => all a (.tail _ member),eq⟩⟩

theorem groups_append {xs ys} :
    Trace h (xs ++ ys) t ↔ ∃ u, Trace h xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

def Complete (p : Program) := Trace initial p initial
theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun w => (trace_iff.mp w).1,fun w => trace_iff.mpr ⟨w,rfl⟩⟩

theorem complete_check {p} : Complete p ↔ check p = true := by
  rw [complete_iff]
  refine ⟨?_,verified⟩
  intro all
  induction p with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨t,ran⟩ := passed_iff.mpr (all g (.head _))
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih (fun x m => all x (.tail _ m))⟩
    rw [Group.check,returned_iff.mp ran];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ss ts p, LexedWith (RegExpModifierParts.lex ss) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpUnicodeRows.Pass strict effective :=
  ⟨fun ⟨a,ts,p,l,r,w⟩ => ⟨a,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,ts,p,l,r,w⟩ => ⟨a,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpUnicodeRows.GroupFlow
