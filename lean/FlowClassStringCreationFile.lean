import FlowClassStringCreationObserve

/-! One continuation consumes all post-call observations. Caught TypeErrors skip it and continue from the exact heap left by argument evaluation and conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCreation.CreationFlow
open Objects
open Flow.Linear (effect sequence machine fetch insist effect_of_implements)
open Flow.Linear.Gate (receiving allow given found)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open PrimitiveHome (key)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires primitive primitive_effect
  allocate object get get_effect)
open StringCalls.ArgumentFlow (methods models input input_effect)
open Objects.Strings.Creation (Input)
open Values (Text Datum)

open Flow.Linear.Commands (exact_run series)

theorem inspect_trace {v h checks t} :
    Flow.Runs machine (Flow.Series.compile (verify v) checks) h () t ↔
      Inspected v h checks t := by
  have done := series (run := fun s x => observe s v x) (walk := inspect v)
    (verify_effect v) (fun _ => rfl) (fun _ _ _ => rfl) h checks
  exact (exact_run done).trans inspect_iff

def command (row : Row) : Code Unit :=
  (call row.call).bind fun out =>
  match row.expected,out with
  | .typeError,.typeError => .done ()
  | .checks a bs,.normal v => Flow.Series.compile (verify v) (a :: bs)
  | _,_ => .blocked "unexpected String result"

theorem commands_iff {h xs t} :
    Flow.Runs machine (Flow.Series.compile command xs) h () t ↔ Runs h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons row rows ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨s,first,later⟩
      rcases row with ⟨x,expect⟩
      obtain ⟨out,u,head,checked⟩ := Flow.Runs.bind_iff.mp first
      have called := call_iff.mp head
      cases expect with
      | typeError =>
        cases out <;> cases checked
        exact .caught called (ih.mp later)
      | checks a bs =>
        cases out with
        | normal v => exact .normal called (inspect_trace.mp checked) (ih.mp later)
        | _ => cases checked
    intro all
    cases all with
    | caught one tail =>
      exact ⟨_,Flow.Runs.bind_iff.mpr ⟨_,_,call_iff.mpr one,.done⟩,ih.mpr tail⟩
    | normal one observed tail =>
      exact ⟨_,Flow.Runs.bind_iff.mpr ⟨_,_,call_iff.mpr one,inspect_trace.mpr observed⟩,ih.mpr tail⟩

def Complete (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command p) initial)
    (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,exec⟩ => ⟨t,commands_iff.mp (Flow.VM.execution_iff.mp exec)⟩,
   fun ⟨t,runs⟩ => ⟨t,Flow.VM.execution_iff.mpr (commands_iff.mpr runs)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCreation.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCreation.CreationFlow
