import FlowClassRegExpChangeCommand

/-! A command boundary carries both the heap and the matcher table. Semantic
    replay preserves every table entry without assuming function extensionality. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}
open RegExpDisplay (Original Render)
open RegExpConstructor (sourceKey)
open StringFlags (prototype)

def Trace (policy : Policy) (name : String) (i : ObjectId) (m : Machine)
    (cs : List Command) (t : Machine) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (command policy name i) cs) m) (Flow.VM.start (.done ()) t)

theorem append {policy name i cs tail} :
    Trace policy name i m (cs ++ tail) t ↔
      ∃ u, Trace policy name i m cs u ∧ Trace policy name i u tail t :=
  Flow.Series.trace_append

theorem trace_iff {name i cs} :
    Trace .checked name i m cs t ↔ execute name i m cs = some t := by
  rw [Trace,Flow.VM.execution_iff]
  induction cs generalizing m with
  | nil =>
    rw [Flow.Series.empty,execute]
    exact ⟨congrArg some,Option.some.inj⟩
  | cons c cs ih =>
    rw [Flow.Series.cons,execute,Option.bind_eq_bind,Assign.bind_some_iff]
    exact ⟨fun ⟨u,ran,tail⟩ => ⟨u,command_iff.mp ran,ih.mp tail⟩,
      fun ⟨u,ran,tail⟩ => ⟨u,command_iff.mpr ran,ih.mpr tail⟩⟩

theorem makes {name i cs} (trace : Trace .observed name i m cs t) : Ran name i m cs t := by
  rw [Trace,Flow.VM.execution_iff] at trace
  induction cs generalizing m with
  | nil =>
    cases Flow.Series.empty.mp trace
    exact .done
  | cons c cs ih =>
    obtain ⟨_,first,later⟩ := Flow.Series.cons.mp trace
    exact .next (follows first) (ih later)

theorem replay (eq : Same m n) {name i cs} (seen : Ran name i m cs t) :
    ∃ u, Trace .observed name i n cs u ∧ Same t u := by
  induction seen generalizing n with
  | done => exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Series.empty.mpr rfl),eq⟩
  | next hit _ ih =>
    obtain ⟨_,run,kept⟩ := command_again eq hit
    obtain ⟨_,more,last⟩ := ih kept
    exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
      ⟨_,run,Flow.VM.execution_iff.mp more⟩),last⟩

theorem checked_replays {name i cs} (ok : Trace .checked name i m cs t) :
    ∃ u, Trace .observed name i m cs u ∧ Same t u :=
  replay (Same.refl _) (executed (trace_iff.mp ok))

theorem observation_iff {name i cs} :
    (∃ u, Trace .observed name i m cs u ∧ Same t u) ↔
      ∃ u, Ran name i m cs u ∧ Same t u := by
  refine ⟨fun ⟨_,ran,last⟩ => ⟨_,makes ran,last⟩,?_⟩
  rintro ⟨_,ran,last⟩
  obtain ⟨_,trace,kept⟩ := replay (Same.refl _) ran
  exact ⟨_,trace,last.heap.trans kept.heap,fun j => (last.slot j).trans (kept.slot j)⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
