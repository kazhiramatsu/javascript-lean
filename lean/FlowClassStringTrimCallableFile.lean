import FlowClassStringTrimCallableBody

/-! The checked conclusion holds for every representable rendering of the function. The converse uses only the resulting type, independent of the host's chosen spelling. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimCallable.CallableFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringFunctionText (ops start fn prototype heap)
open StringFunctionText.FunctionFlow (engine models declares)
open StringCalls.LoopFlow (fixed)
open StringTrim.TrimFlow (borrow borrow_iff)

def Complete (p : Program) := ∀ s, Text.Representable s → Trace p s

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun all => ⟨StringFunctionText.allocated,StringTrim.loaned rfl,
    fun s valid => trace_iff.mp (all s valid)⟩,
   fun ok s valid => trace_iff.mpr (ok.2.2 s valid)⟩

theorem accepted_iff {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  intro all
  obtain ⟨_,tag,_,_,_,read,same⟩ := trace_iff.mp (all [] (allowed_iff.mp rfl))
  change some (Assignments.ascii "string") = some tag at read
  cases read
  exact same

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringTrimCallable.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringTrimCallable.CallableFlow
