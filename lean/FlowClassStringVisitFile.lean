import FlowClassStringVisitExact

/-! The source certificate uses the actual receiver and its inherited method table. The checked and relational profiles are interchangeable, including caught conversions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

def Complete (p : Program) : Prop := ∃ i x out, Trace p i x out

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨i,x,out,trace⟩
    obtain ⟨built,read,ran,observed,updates,writes,matched⟩ := trace_iff.mp trace
    exact ⟨StringForm.specified,i,x,out,updates,built,read,ran,Strings.effects ran,
      observed,writes,matched⟩
  rintro ⟨_,i,x,out,updates,built,read,ran,_,observed,writes,matched⟩
  exact ⟨i,x,out,trace_iff.mpr ⟨built,read,ran,observed,updates,writes,matched⟩⟩

theorem accepted_iff {p} : Complete p ↔ check p = true :=
  ⟨fun ⟨_,_,_,ran⟩ => passed ran,fun ok => complete_iff.mpr (verified ok)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringVisit.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringVisit.VisitFlow
