import FlowClassRegExpCatch

/-! A failed pattern or flags parse. Even in the inverse direction the
    short constructor model must have performed the two allocations and
    prevented every normal continuation, as witnessed by Rejected. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpInvalid.InvalidFlow
open Objects
open StringScripts (World)
open RegExpInvalid (initial raised)
open RegExpInvalid.ErrorFlow (Trace trace_iff)

def invalid (s f : Values.Text) := (RegExpFault.diagnose s f).isSome

def Complete (p : Program) := Trace invalid p.target p.route raised.2

theorem check_iff {p} : Complete p ↔ check p = true :=
  ⟨fun ran => (trace_iff.mp ran).1,fun hit => trace_iff.mpr ⟨hit,rfl⟩⟩

theorem complete_iff {p} : Complete p ↔ Verified p := by
  refine ⟨fun ran => verified (check_iff.mp ran),?_⟩
  intro ok
  have halt := ok.interrupted (fun _ _ => none)
  apply check_iff.mpr
  rw [check]
  cases failed : p.target.failed with
  | true => rfl
  | false =>
    rw [RegExpFault.unrecognized failed] at halt
    cases halt

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ RegExpInvalid.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpInvalid.InvalidFlow
