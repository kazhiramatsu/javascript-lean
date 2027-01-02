import FlowClassWordIteration

/-! A matched iterator script performs two distinct result allocations at completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWordIterator.WordFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpSteps.StepFlow (Schedule)
open RegExpWord (Started Compared Applied intrinsic launch)
open RegExpWord.WordFlow (double Twice twice_iff)
open RegExpIterator (initial clone)
open RegExpIterator.CloneFlow (generate generate_iff launched valid)
open Strings.WordPattern (Reply done)
open StringScripts (World)
variable {p : Program} {t : World}

def Complete (p : Program) := ∃ t, Trace p t

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,run⟩
    obtain ⟨fresh,both,same,fin⟩ := trace_iff.mp run
    have ok := Strings.allowed_iff.mp (valid fresh.captured)
    obtain ⟨w,first,last⟩ := (twice_iff fresh.ready ok.2).mp both
    exact ⟨fresh,⟨w,t,first,last⟩,same,fin⟩
  rintro ⟨fresh,⟨w,t,first,last⟩,same,fin⟩
  have ok := Strings.allowed_iff.mp (valid fresh.captured)
  exact ⟨t,trace_iff.mpr ⟨fresh,(twice_iff fresh.ready ok.2).mpr ⟨w,first,last⟩,same,fin⟩⟩

theorem checked_iff : Complete p ↔ check p = true := by
  refine ⟨fun done => ?_,fun ok => complete_iff.mpr (verified ok)⟩
  obtain ⟨fresh,seen,same,fin⟩ := complete_iff.mp done
  have ok := Strings.allowed_iff.mp (valid fresh.captured)
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Harness.same_iff,Strings.allowed_iff]
  exact ⟨⟨⟨ok,(RegExpWord.repeated_iff ok _).mpr seen⟩,same⟩,fin⟩

theorem distinct_results (ok : Trace p t) :
    ∃ w i j, i ≠ j ∧ w.node i = some (IteratorResult.object 0 .undef true) ∧
      IteratorResult.Created w 0 .undef true j t ∧
      t.node i = some (IteratorResult.object 0 .undef true) := by
  obtain ⟨fresh,both,_⟩ := trace_iff.mp ok
  exact RegExpWord.WordFlow.two_objects fresh.ready
    (Strings.allowed_iff.mp (valid fresh.captured)).2 both

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpWordScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpWordIterator.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpWordIterator.WordFlow
