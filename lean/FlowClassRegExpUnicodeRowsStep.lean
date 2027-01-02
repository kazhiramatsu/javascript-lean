import FlowClassRegExpUnicodeExecFile
import Test262RegExpUnicodeRows
import FlowSeries

/-! Reuse one RegExp identity, its matcher and the growing heap
    across successive subject strings in the same group. -/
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

def query (c : Context) (q : Query) : Code Unit :=
  RegExpUnicodeExec.ExecFlow.row .ecma2025 c q.subject (goals q.expected)

theorem query_iff {q} : Runs machine (query c q) h () t ↔ Checked c h q t := by
  rw [query,row_iff]
  constructor
  · rintro ⟨out,ran,all⟩
    refine ⟨out,ran,?_,all⟩
    rw [← RegExpUnicodeExec.ordinary]
    exact RegExpUnicodeExec.call_iff.mpr ran.2
  exact fun ⟨out,ran,_,all⟩ => ⟨out,ran,all⟩

theorem step_iff {q} : Runs machine (query c q) h () t ↔ step c h q = some t := by
  rw [query_iff]
  refine ⟨?_,checked⟩
  rintro ⟨out,ran,_,goals⟩
  have yes := ((all_effect ..).run.mp ((checked_all ran.2).mpr ⟨goals,rfl⟩)).1
  rw [step,invoked_iff.mpr ran]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [yes]
  rfl

def Sequence (c : Context) (h : World) (xs : List Query) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (query c) xs) h) (Flow.VM.start (.done ()) t)

theorem sequence_iff {xs} : Sequence c h xs t ↔ Calls c h xs t := by
  rw [Sequence,Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .more (query_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | more one tail => exact ⟨_,query_iff.mpr one,ih.mpr tail⟩

theorem calls_iff {xs} : Sequence c h xs t ↔ calls c h xs = some t := by
  rw [sequence_iff]
  refine ⟨?_,called⟩
  intro ok
  induction ok with
  | done => rfl
  | more head _ ih =>
    rw [calls,step_iff.mp (query_iff.mpr head)]
    exact ih

theorem append {xs ys} :
    Sequence c h (xs ++ ys) t ↔ ∃ u, Sequence c h xs u ∧ Sequence c u ys t :=
  Flow.Series.trace_append

end JsProof.Test262.RegExpUnicodeRows.GroupFlow
