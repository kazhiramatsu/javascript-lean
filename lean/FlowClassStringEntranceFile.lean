import FlowClassStringEntranceAction
import FlowSeries

/-! Initialize the optional binding once outside the callbacks. Carry the terminal state of each caught conversion to the following assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringEntrance.EntranceFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch Confirms)
open Strings.Entrance (Result Failure)
open StringScripts (World operations)
open StringScripts.StringFlow (V Code methods models operand operand_effect arguments_effect harness)
open StringGuard.GuardFlow (resolve resolve_iff)
open Flow.UnicodeSchedule (start start_iff)

def install : Binding → Code Unit
  | none => .done ()
  | some (name,x) => StringScripts.StringFlow.bindName name true x

theorem install_iff {m : Method} {b h} :
    Runs machine (install b) (StringGuard.initial m.target).heap () h ↔
      prepare m b = some h := by
  rw [Flow.Linear.runs_iff]
  cases b with
  | none => exact ⟨fun eq => congrArg some (congrArg Prod.snd (Option.some.inj eq)),
        fun eq => by cases eq; rfl⟩
  | some pair =>
    obtain ⟨name,x⟩ := pair
    rw [install,StringScripts.StringFlow.bind_effect,prepare]
    cases StringScripts.define name true x (StringGuard.initial m.target).heap with
    | none => constructor <;> intro no <;> cases no
    | some s => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

theorem steps_iff {m h xs t} : Runs machine (Flow.Series.compile (action m) xs) h () t ↔
    Steps m h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .next (action_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | next one tail => exact ⟨_,action_iff.mpr one,ih.mpr tail⟩

def scriptPlan (p : Program) : Code Unit :=
  (install p.binding).bind fun _ => Flow.Series.compile (action p.method) (p.first :: p.rest)

def Complete (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p) (StringGuard.initial p.method.target).heap)
    (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,run⟩
    obtain ⟨_,s,ready,steps⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    exact ⟨s,t,install_iff.mp ready,steps_iff.mp steps⟩
  rintro ⟨s,t,ready,steps⟩
  exact ⟨t,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨_,s,install_iff.mpr ready,steps_iff.mpr steps⟩)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringEntrance.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringEntrance.EntranceFlow
