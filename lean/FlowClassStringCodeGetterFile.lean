import FlowClassStringCodeGetterSetup

/-! The witness is a read-only check of the actual descriptor and function body. Calls between the observations run with the freshly installed getter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto user)
open StringScripts.StringFlow (Code V fire fires allocate)
open PrimitiveHome (key)
open Values (Text)
open StringRegExp.DescriptorFlow (attributesPlan attributes_effect defineAt define_iff)
open StringCodes.CodesFlow (reference reference_iff)

def scriptPlan (p : Program) : Code Unit :=
  (install p.name p.k).bind fun _ => (witness p.k).bind fun _ =>
    (Flow.Series.compile StringCodes.CodesFlow.command p.assertions).bind fun _ => witness p.k

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,exec⟩
    obtain ⟨_,h,init,run⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp exec)
    obtain ⟨_,_,first,later⟩ := Runs.bind_iff.mp run
    obtain ⟨before,rfl⟩ := witness_iff.mp first
    obtain ⟨_,u,calls,last⟩ := Runs.bind_iff.mp later
    exact ⟨_,u,install_iff.mp init,before,StringCodes.CodesFlow.program_iff.mp calls,
      (witness_iff.mp last).1⟩
  rintro ⟨h,t,init,before,calls,after⟩
  exact ⟨t,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨_,_,install_iff.mpr init,Runs.bind_iff.mpr ⟨_,_,witness_iff.mpr ⟨before,rfl⟩,
      Runs.bind_iff.mpr ⟨_,_,StringCodes.CodesFlow.program_iff.mpr calls,
        witness_iff.mpr ⟨after,rfl⟩⟩⟩⟩)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCodeGetter.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCodeGetter.GetterFlow
