import FlowClassRegExpRejectRun

/-! A fresh start followed by all the caught TypeErrors. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchReject.RejectFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open RegExpMatch (literalId initial operations Construct)
open RegExpMatch.AccessFlow (path path_effect resolves assign_effect)
open SpeciesConstructor (ctorKey)
open StringScripts (World proto)
open StringScripts.StringFlow (V Code fire fires basic basic_effect allocate)
open StringMatchIterator (species)
variable {g : Gate} {p : Program} {x : Probe} {h t u : World} {v : V}

def Complete (p : Program) := ∃ t, File p t

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨ok,h,boot,rest⟩ := file_iff.mp ran
    exact ⟨ok,h,t,boot,rest⟩
  rintro ⟨ok,h,t,boot,rest⟩
  exact ⟨t,file_iff.mpr ⟨ok,h,boot,rest⟩⟩

theorem complete_check : Complete p ↔ check p = true := by
  rw [complete_iff]
  refine ⟨?_,verified⟩
  rintro ⟨ok,h,t,boot,rest⟩
  rw [check,Strings.allowed_iff.mpr ok,install_iff.mp (began_iff.mpr boot)]
  change (run p h p.items).isSome = true
  rw [run_iff.mp (history_iff.mpr rest)]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpWordScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpMatchReject.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpMatchReject.RejectFlow
