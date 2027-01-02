import FlowClassStringCompareHandler

/-! Preserve the parser, full source binding and original script contract. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLocaleFields.CasesFlow
open StringCaseChecks.CasesFlow (PairTrace LoopTrace Protected handler locale_pair locale_loop locale_handler)

def Complete : Program → Prop
  | .loop p => LoopTrace true p
  | .handler p => ∃ z, Protected true (handler p) z
  | .pair p => PairTrace true p

theorem complete_iff {p} : Complete p ↔ Verified p := by
  rw [Verified.eq_def]
  have exactBody : Complete p ↔
      match p with
      | .loop l => Looped l
      | .handler c => ∃ z, c.Passed z
      | .pair a => Indexed a := by
    cases p with
    | loop => exact locale_loop
    | handler => exact exists_congr fun _ => locale_handler
    | pair => exact locale_pair
  exact ⟨fun ok => ⟨StringLocale.installed _,exactBody.mp ok⟩,
    fun ok => exactBody.mpr ok.2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringLocaleFields.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringLocaleFields.CasesFlow
