import FlowClassStringRawGetterReplace

/-! The first command constructs and binds the template. Subsequent assertions may throw and recover, so the terminal heap of each command is the input to the next. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto user raiseError)
open StringScripts.StringFlow (Code V fire fires allocate)
open StringRaw.RawFlow (methods models resolve resolve_iff)
open StringCodes.CodesFlow (reference reference_iff)
open StringRawAssign.AssignFlow (location location_iff)
open StringRegExp.DescriptorFlow (attributesPlan attributes_effect defineAt define_iff installed_iff)
open PrimitiveHome (key)
open Values (Text)

theorem program_iff {name h xs t} : Runs machine (Flow.Series.compile (command name) xs) h () t ↔
    Ran name h xs t := by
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

def scriptPlan (p : Program) : Code Unit :=
  (StringRaw.RawFlow.command (.bind p.name p.init)).bind fun _ =>
    Flow.Series.compile (command p.name) p.steps

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,exec⟩
    obtain ⟨_,h,init,run⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp exec)
    exact ⟨h,t,StringRaw.RawFlow.command_iff.mp init,program_iff.mp run⟩
  rintro ⟨h,t,init,run⟩
  exact ⟨t,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨_,h,StringRaw.RawFlow.command_iff.mpr init,program_iff.mpr run⟩)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringRawGetter.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringRawGetter.GetterFlow
