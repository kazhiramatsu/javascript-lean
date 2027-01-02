import FlowClassStringCodeHookCall
import FlowClassStringRawFile

/-! Create the closure table at the declaration site. The projection and shift paths use the saved value in that table's own heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeHooks.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V)
open StringCodes.CodesFlow (resolve resolve_iff inputs_iff convert walk_runs)
open StringCalls.ArgumentFlow (input)
open StringSplitOrder (Methods ops)
open StringSplitOrder.OrderFlow (source source_iff methods models)
open Values (Text Datum)

open StringRaw.RawFlow (store store_iff)

def performPlan (ms : Methods) (name : String) : Action → Code Unit
  | .compare _ i want => projection ms name i want
  | .shift want => .read fun h => fetch (h.extra.read name) fun v => shiftedPlan ms v want

theorem perform_iff {ms name a h t} :
    Runs machine (performPlan ms name a) h () t ↔ Performed ms h name a t := by
  constructor
  · intro ran
    cases a with
    | compare guarded i expected =>
      rw [performPlan,projection_iff] at ran
      cases guarded with
      | false => exact .compared ran
      | true => exact .normalTry ran
    | shift want =>
      rw [performPlan,Flow.Linear.runs_iff,effect,Flow.Linear.lookup,
        Option.bind_eq_bind,Assign.bind_some_iff] at ran
      obtain ⟨_,read,shift⟩ := ran
      exact .caught read (shifted_iff.mp (Flow.Linear.runs_iff.mpr shift))
  intro acted
  cases acted with
  | compared expected | normalTry expected => exact projection_iff.mpr expected
  | caught read shifted =>
    rw [performPlan,Flow.Linear.runs_iff,effect,Flow.Linear.lookup,
      Option.bind_eq_bind,Assign.bind_some_iff]
    exact ⟨_,read,Flow.Linear.runs_iff.mp (shifted_iff.mpr shifted)⟩

def command (r : Row) : Code Unit :=
  (source [] (.object r.entries)).bind fun pair =>
    (store r.name pair.1).bind fun _ => performPlan pair.2 r.name r.action

theorem command_iff {h r t} :
    Runs machine (command r) h () t ↔ Step h r t := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,ms⟩,a,load,body⟩
    obtain ⟨_,_,wrote,action⟩ := Runs.bind_iff.mp body
    rw [store_iff.mp wrote] at action
    exact ⟨v,a,ms,source_iff.mp load,latest ..,perform_iff.mp action⟩
  rintro ⟨v,a,ms,load,_,action⟩
  exact ⟨(v,ms),a,source_iff.mpr load,
    Runs.bind_iff.mpr ⟨_,_,store_iff.mpr rfl,perform_iff.mpr action⟩⟩

theorem program_iff {h xs t} : Runs machine (Flow.Series.compile command xs) h () t ↔
    Ran h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .more (command_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | more one tail => exact ⟨_,command_iff.mpr one,ih.mpr tail⟩

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command p) StringCodes.initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,exec⟩ => ⟨t,program_iff.mp (Flow.VM.execution_iff.mp exec)⟩,
   fun ⟨t,runs⟩ => ⟨t,Flow.VM.execution_iff.mpr (program_iff.mpr runs)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCodeHooks.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCodeHooks.HookFlow
