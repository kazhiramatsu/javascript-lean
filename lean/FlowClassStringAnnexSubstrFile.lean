import FlowClassStringSeries
import Test262StringAnnexSubstr

/-! Annex B supplies substr only in enabled realms. The VM
    executes the same sequence of conversion requests as the standard
    string library and preserves all intermediate effects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAnnexSubstr.SubstrFlow
open StringScripts (World initial)
open StringScripts.StringFlow (Trace plain plain_models trace_run)

def Available (enabled : Bool) (p : Program) : Prop :=
  entry ∈ table enabled "String" ∧ StringScripts.calls p = true ∧
    ∃ t, Trace plain (library enabled) initial p t

theorem available_iff {enabled p} : Available enabled p ↔ checkIn enabled p = true := by
  rw [Available,table_at,checkIn,StringScripts.check,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨yes,used,t,ran⟩
    refine ⟨yes,used,?_⟩
    rw [(trace_run plain_models).mp ran]
    rfl
  rintro ⟨yes,used,ok⟩
  cases ran : StringScripts.run (library enabled) initial p with
  | none => rw [ran] at ok; cases ok
  | some t => exact ⟨yes,used,t,(trace_run plain_models).mpr ran⟩

def Complete (p : Program) : Prop := ∀ enabled, Available enabled p ↔ enabled = true

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun all => verified (available_iff.mp ((all true).mpr rfl)),
   fun proof enabled => available_iff.trans (proof.2 enabled).1⟩

theorem unavailable (p : Program) : ¬Available false p :=
  fun ok => Bool.noConfusion ((table_at false).mp ok.1)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringAnnexSubstr.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringAnnexSubstr.SubstrFlow
