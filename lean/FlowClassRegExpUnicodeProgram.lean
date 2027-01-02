import FlowClassRegExpUnicodeInvoke

/-! Arm the same literal that will be invoked. Setup can install
    and lock lastIndex. The probes see the heap after either exit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeExec.ExecFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter wrapperPrototype)
open StringScripts.StringFlow (Code V fire fires allocate)
open Values (Text Datum)
open RegExpMatch.AccessFlow (load load_effect path_effect resolves)
open RegExpCursor (Context)
open RegExpUnicode (Edition)
variable {h t : World} {i : ObjectId} {book : Edition} {c : Context} {s : Text}

open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpItems.ItemFlow (prepared_iff)
open RegExpMatch.AccessFlow (checked)
variable {p : Program}

theorem invoked_iff {r} :
    invoke book c h s = some (r,t) ↔ Invoked book c h s (r,t) := by
  refine ⟨invoked,?_⟩
  rintro ⟨present,called⟩
  rw [invoke,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr present)]
  exact call_iff.mpr called

def run (book : Edition) (p : Program) (c : Context) : Code Unit :=
  (RegExpMatch.AccessFlow.path (path p.setup)).bind fun _ =>
  (setup c.id p.setup).bind fun _ =>
  row book c p.input p.goals

theorem run_iff :
    Runs machine (run book p c) h () t ↔ Checked book c h p t := by
  rw [run,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,found,cont⟩
    obtain ⟨present,rfl⟩ := (path_effect ..).run.mp found
    obtain ⟨_,u,prepared,called⟩ := Runs.bind_iff.mp cont
    obtain ⟨res,all⟩ := row_iff.mp called
    exact ⟨u,res,⟨resolves.mp present,setup_iff.mp prepared⟩,all⟩
  rintro ⟨u,res,⟨found,prepared⟩,hit⟩
  exact ⟨_,_,(path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩,
    .bind (setup_iff.mpr prepared) (row_iff.mpr ⟨res,hit⟩)⟩

theorem execute_iff :
    Runs machine (run book p c) h () t ↔ execute book c h p = some t := by
  rw [run_iff]
  refine ⟨?_,RegExpUnicodeExec.checked⟩
  rintro ⟨u,res,⟨found,prepared⟩,hit,checks⟩
  have all := ((all_effect ..).run.mp ((checked_all hit.2).mpr ⟨checks,rfl⟩)).1
  rw [execute,arm,ite_eq_left (resolves.mpr found),prepared_iff.mpr prepared]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [invoked_iff.mpr hit]
  dsimp only [Option.bind_some]
  rw [ite_eq_left all]

end JsProof.Test262.RegExpUnicodeExec.ExecFlow
