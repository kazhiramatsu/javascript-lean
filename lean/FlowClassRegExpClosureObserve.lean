import FlowClassRegExpClosureDeclare

/-! Observe the actual reply or save a normal value in an existing binding. The model's sentinel for unavailable accessor behavior cannot pass either observation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

theorem fetch_iff {S A B : Type} {x : Option A} {k : A → Flow.Linear.Code S B}
    {s b t} : Runs machine (fetch x k) s b t ↔ ∃ a, x = some a ∧ Runs machine (k a) s b t := by
  cases x with
  | none => exact ⟨fun no => (by cases no),fun ⟨_,no,_⟩ => by cases no⟩
  | some a =>
    refine ⟨fun run => ⟨a,rfl,run⟩,?_⟩
    rintro ⟨_,eq,run⟩
    cases eq
    exact run

def inspect : Observation → Completion → Code Unit
  | .result expected,c => observe expected c
  | .save name,.normal v => .read fun h => fetch (localVar h name) fun _ =>
      .write (write h name v) (.done ())
  | .save _,_ => .blocked "normal result required for binding"

theorem inspect_iff {g h out t} :
    Runs machine (inspect g out) h () t ↔ Checked g (out,h) t := by
  constructor
  · intro run
    cases g with
    | result => exact .asserted (observe_iff.mp run)
    | save name =>
      cases out with
      | normal v =>
        obtain ⟨_,found,put⟩ := fetch_iff.mp (Runs.read_iff.mp run)
        cases put
        rename_i done
        cases done
        exact .saved found (read_back ..)
      | _ => cases run
  intro ok
  cases ok with
  | asserted checked => exact observe_iff.mpr checked
  | saved found _ => exact Runs.read_iff.mpr (fetch_iff.mpr ⟨_,found,.write .done⟩)

theorem rejects_sentinel {g h t} :
    ¬ Runs machine (inspect g (.throwValue .undef)) h () t := by
  intro run
  cases inspect_iff.mp run with
  | asserted checked =>
    cases checked with
    | raised accepted => cases accepted

end JsProof.Test262.RegExpClosures.ClosureFlow
