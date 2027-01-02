import FlowClassRegExpDirectionRow

/-! The restricted statements contain no shared bindings or retained
    receivers. Reset to the fresh observable realm before each one.
    The trace still ends in the heap of the final comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectional.DirectionFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPattern (initial)

def rows : Program → List (List Object) → Code Unit
  | [],_ => .done ()
  | r::rs,layouts => .write initial <| (row (layouts.headD []) r).bind fun _ =>
      rows rs layouts.tail

theorem rows_iff {p h} :
    (∃ layouts t, Runs machine (rows p layouts) h () t) ↔ All p := by
  induction p generalizing h with
  | nil => exact ⟨fun _ => .empty,fun _ => ⟨[],h,.done⟩⟩
  | cons r rs ih =>
    constructor
    · rintro ⟨layouts,t,hit⟩
      rw [rows,Runs.write_iff,Runs.bind_iff] at hit
      obtain ⟨_,u,first,rest⟩ := hit
      exact .step (row_iff.mp ⟨_,first⟩) (ih.mp ⟨_,_,rest⟩)
    intro all
    cases all with
    | step seen rest =>
      obtain ⟨extra,head⟩ := row_iff.mpr seen
      rename_i u
      obtain ⟨layouts,t,tail⟩ := (ih (h := u)).mpr rest
      exact ⟨extra::layouts,t,.write (.bind head tail)⟩

theorem rows_exact {p h} :
    (∃ t, Runs machine (rows p []) h () t) ↔ every p = true := by
  induction p generalizing h with
  | nil => exact ⟨fun _ => rfl,fun _ => ⟨h,.done⟩⟩
  | cons r rs ih =>
    change _ ↔ ((run r).isSome && every rs) = true
    rw [Bool.and_eq_true_iff]
    constructor
    · rintro ⟨t,hit⟩
      rw [rows,Runs.write_iff,Runs.bind_iff] at hit
      obtain ⟨_,u,first,rest⟩ := hit
      rw [row_exact.mp first]
      exact ⟨rfl,ih.mp ⟨_,rest⟩⟩
    rintro ⟨someRun,all⟩
    cases eq : run r with
    | none => rw [eq] at someRun; cases someRun
    | some u =>
      obtain ⟨t,rest⟩ := (ih (h := u)).mpr all
      exact ⟨t,.write (.bind (row_exact.mpr eq) rest)⟩

def Complete (p : Program) : Prop :=
  p ≠ [] ∧ ∃ layouts t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (rows p layouts) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨someRows,layouts,t,hit⟩ => ⟨someRows,rows_iff.mp
    ⟨layouts,t,Flow.VM.execution_iff.mp hit⟩⟩,
   fun ⟨someRows,all⟩ => by
     obtain ⟨layouts,t,hit⟩ := (rows_iff (h := initial)).mpr all
     exact ⟨someRows,layouts,t,Flow.VM.execution_iff.mpr hit⟩⟩

def Trace (p : Program) (t : World) :=
  p ≠ [] ∧ Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (rows p []) initial) (Flow.VM.start (.done ()) t)

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true := by
  rw [check,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨t,ne,hit⟩
    exact ⟨by cases p with
      | nil => exact False.elim (ne rfl)
      | cons => rfl,rows_exact.mp ⟨_,Flow.VM.execution_iff.mp hit⟩⟩
  rintro ⟨ne,all⟩
  obtain ⟨t,hit⟩ := (rows_exact (h := initial)).mpr all
  exact ⟨t,(fun eq => by rw [eq] at ne; cases ne),Flow.VM.execution_iff.mpr hit⟩

end JsProof.Test262.RegExpDirectional.DirectionFlow
