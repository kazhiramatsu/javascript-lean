import FlowClassLiteralFile

/-! Dropping the existing-field guard only affects writes. Every
    checked trace still runs with that guard removed and preserves its
    entire result. Every such trace projects to the older relation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def Ran (requireOwn helper : Bool) (h : Store) (s : Statement) (a : Store)
    (log : Log) : Prop := Flow.Runs machine (instruction requireOwn helper s) h log a

theorem ordinary_write {helper h x k v a log} :
    Ran false helper h (.write x k v) a log ↔ Written h x k v a ∧ log = [] := by
  rw [Ran,instruction,stamp,Flow.Runs.bind_iff,← written,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,_,left,right⟩
    cases right
    exact ⟨left,rfl⟩
  · rintro ⟨ran,rfl⟩
    exact ⟨(),a,ran,.done⟩

theorem checked_step {helper h s a log} :
    Ran true helper h s a log ↔
      ∃ note, step helper h s = some (a,note) ∧ log = note.toList := by
  rw [Ran,Flow.Linear.runs_iff,step_effect]
  cases step helper h s with
  | none => exact ⟨(fun x => nomatch x),fun ⟨_,no,_⟩ => nomatch no⟩
  | some pair =>
    rcases pair with ⟨b,note⟩
    constructor
    · intro eq; cases eq; exact ⟨note,rfl,rfl⟩
    · rintro ⟨_,eq,rfl⟩; cases eq; rfl

theorem relax_step {helper h s a log} (ran : Ran true helper h s a log) :
    Ran false helper h s a log := by
  cases s with
  | write x k v =>
    obtain ⟨note,seen,rfl⟩ := checked_step.mp ran
    have legacy := step_sound seen
    cases legacy with
    | write valid => exact ordinary_write.mpr ⟨valid,rfl⟩
  | declare _ e => cases e <;> exact ran
  | _ => exact ran

theorem step_project {helper h s a log} (ran : Ran false helper h s a log) :
    ∃ note, Step helper h s (a,note) ∧ log = note.toList := by
  have kept (ok : Ran true helper h s a log) :
      ∃ note, Step helper h s (a,note) ∧ log = note.toList := by
    obtain ⟨note,seen,rfl⟩ := checked_step.mp ok
    exact ⟨note,step_sound seen,rfl⟩
  cases s with
  | write x k v =>
    obtain ⟨seen,rfl⟩ := ordinary_write.mp ran
    exact ⟨none,.write seen,rfl⟩
  | declare _ e => cases e <;> exact kept ran
  | _ => exact kept ran

theorem relax_block {helper h ss t log}
    (ran : Flow.Runs machine (block true helper ss) h log t) :
    Flow.Runs machine (block false helper ss) h log t := by
  induction ss generalizing h log with
  | nil => exact ran
  | cons s ss ih =>
    obtain ⟨head,m,tail,first,rest,rfl⟩ := Flow.Batches.cons.mp ran
    exact Flow.Batches.cons.mpr ⟨head,m,tail,relax_step first,ih rest,rfl⟩

theorem project_block {helper h ss t log}
    (ran : Flow.Runs machine (block false helper ss) h log t) :
    Run helper h ss ⟨t,log⟩ := by
  induction ss generalizing h log with
  | nil => cases ran; exact .nil
  | cons s ss ih =>
    obtain ⟨head,m,tail,first,rest,rfl⟩ := Flow.Batches.cons.mp ran
    obtain ⟨note,ok,rfl⟩ := step_project first
    cases note <;> exact .cons ok (ih rest)

theorem statements_iff {requireOwn helper ss r} :
    Traced requireOwn helper (.statements ss) r ↔
    Flow.Runs machine (block requireOwn helper ss) (initial ss) r.events r.final := by
  rw [Traced,Flow.VM.execution_iff,compile,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,h,head,tail⟩
    have eq := Flow.Linear.runs_iff.mp head
    rw [setup_effect] at eq
    cases eq
    exact tail
  · exact fun tail => ⟨_,_,Flow.Linear.runs_iff.mpr (setup_effect _ _),tail⟩

theorem relax {helper p r} (ran : Traced true helper p r) : Traced false helper p r := by
  cases p with
  | missing => exact ran
  | statements => exact statements_iff.mpr (relax_block (statements_iff.mp ran))

theorem project_run {helper p r} (ran : Traced false helper p r) :
    ObjectLiteral.Executed helper p r := by
  cases p with
  | missing => exact sound ran
  | statements => exact .statements (project_block (statements_iff.mp ran))

end JsProof.Test262.ObjectLiteral.LiteralFlow
