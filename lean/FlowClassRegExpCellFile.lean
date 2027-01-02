import FlowClassRegExpCellReplay

/-! Connect the same source to both the relational and executable checks.
    Whole-program traces also retain the final slot table and binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCell.CellFlow
open Objects
open Values (Text)
open StringScripts (World)
open StringScripts.StringFlow (fire fires Code)
open StringFlags (Scope Realm)
open RegExpSetSite (Language Literal createRx)
open RegExpSetSite.SiteFlow (Engine Models codePoint codePoint_models evaluate evaluate_iff
  observed_iff createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Flow (Runs)
open Flow.Linear (machine sequence effect effect_of_implements Cell fetch)
variable {α : Type} {m : Language α} {exe : Engine α}
open RegExpBirth.BirthFlow (reserve reserved)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpModifier (initial)

def Accepted (m : Language α) (exe : Engine α) (p : Program) :=
  ∃ t, ScriptTrace m exe p t

theorem accepted_iff (ok : Models exe m) {p} : Accepted m exe p ↔ RegExpCell.Complete m p := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨_,begin,rest⟩ := Assign.bind_some_iff.mp ((script_iff ok).mp ran)
    exact ⟨_,_,started begin,executed rest⟩
  rintro ⟨r,t,first,ran⟩
  obtain ⟨scope,trace⟩ := replay ok ran r.realm.scope
  refine ⟨rescope t scope,(script_iff ok).mpr ?_⟩
  rw [dispatch,lifted.mpr first]
  exact (trace_iff ok).mp trace

def Complete := Accepted language engine

theorem complete_iff {p} : Complete p ↔ Verified p := accepted_iff supports

theorem check_iff {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun good => complete_iff.mpr (verified good)⟩
  rintro ⟨_,hit⟩
  rw [check,(script_iff supports).mp hit]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpSetScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCell.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCell.CellFlow
