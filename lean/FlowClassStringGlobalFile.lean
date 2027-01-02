import FlowClassStringGlobalRun

/-! Both script modes run on the same original global. The heap after both declarations, both assignments and the conversion is fixed by the executable steps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGlobal.GlobalFlow
open Objects
open Objects.TopLevel
open Flow.Linear (machine fetch fetching insist insisting)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringOverride.OverrideFlow (allocate allocation_iff methods models)

theorem execute_iff {p w} (strict : Bool) : execute p = some w ↔ Runs p strict w := by
  refine ⟨fun hit => ran hit strict,?_⟩
  rintro ⟨a,b,i,j,c,d,e,f,one,two,fresh,bound,_,hit,applied,wrote,seen⟩
  unfold execute
  refine Assign.bind_some_iff.mpr ⟨a,(introduce_iff strict).mpr one,?_⟩
  refine Assign.bind_some_iff.mpr ⟨b,(introduce_iff strict).mpr two,?_⟩
  rw [fresh.2]
  dsimp only
  rw [guard,ite_eq_left (fresh_method hit)]
  refine Assign.bind_some_iff.mpr ⟨(),rfl,?_⟩
  refine Assign.bind_some_iff.mpr ⟨d,(place_iff strict).mpr bound,?_⟩
  refine Assign.bind_some_iff.mpr ⟨(.normal (.primitive (.text p.body)),e),applied.run,?_⟩
  dsimp only
  rw [guard,ite_eq_left rfl]
  refine Assign.bind_some_iff.mpr ⟨(),rfl,?_⟩
  exact Assign.bind_some_iff.mpr ⟨f,(place_iff strict).mpr wrote,StringCreation.inspect_iff.mpr seen⟩

theorem exact_trace {strict p w} : Trace strict p w ↔ execute p = some w :=
  trace_iff.trans (execute_iff strict).symm

theorem same_heap {left right p u v} (a : Trace left p u) (b : Trace right p v) : u = v :=
  Option.some.inj ((exact_trace.mp a).symm.trans (exact_trace.mp b))

def Complete (p : Program) := ∃ w, ∀ strict, Trace strict p w

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨w,t⟩ => ⟨w,fun strict => trace_iff.mp (t strict)⟩,
   fun ⟨w,r⟩ => ⟨w,fun strict => trace_iff.mpr (r strict)⟩⟩

theorem accepted_iff {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨w,ran⟩
  rw [check,exact_trace.mp (ran false)]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringGlobal.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringGlobal.GlobalFlow
