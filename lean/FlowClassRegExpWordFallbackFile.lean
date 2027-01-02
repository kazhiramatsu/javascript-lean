import FlowClassWordChain

/-! Whole-script correspondence includes arbitrary rebinding, independently of the actual arguments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWordFallback.BindingFlow
open Objects
open Flow.Linear (machine isolate)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpWord (Argument Binding Builtin Reloaded Compared Projects)
open RegExpWord.BindingFlow (Routine active reload reload_iff replace replace_iff
  project project_iff subject_valid)
open RegExpWord.WordFlow (walk history_iff)
open RegExpSteps.StepFlow (Schedule)
open StringScripts (World)
variable {p : Body} {b d : Binding} {a : Argument} {h : World} {xs ys : List Argument}

def Complete (q : Program) : Prop :=
  (∃ t, History q.body {} (q.first::q.rest) t) ∧
  ∀ b a, ∃ pads, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (helper q.body pads a) b) (Flow.VM.start (.done ()) (b.argument a))

theorem complete_iff {q : Program} : Complete q ↔ Verified q := by
  constructor
  · rintro ⟨⟨t,run⟩,all⟩
    refine ⟨⟨t,history.mp run⟩,fun b a => helper_iff.mp ?_⟩
    obtain ⟨pads,trace⟩ := all b a
    exact ⟨pads,Flow.VM.execution_iff.mp trace⟩
  rintro ⟨⟨t,run⟩,all⟩
  refine ⟨⟨t,history.mpr run⟩,fun b a => ?_⟩
  obtain ⟨pads,ran⟩ := helper_iff.mpr (all b a)
  exact ⟨pads,Flow.VM.execution_iff.mpr ran⟩

theorem checked_iff {q : Program} : Complete q ↔ check q = true := by
  refine ⟨fun ok => ?_,fun ok => complete_iff.mpr (verified ok)⟩
  obtain ⟨_,_,fresh,h,run,_⟩ := (complete_iff.mp ok).2 {} q.first
  have valid := subject_valid fresh
  rw [check,Body.pass,Bool.and_eq_true,Strings.allowed_iff]
  exact ⟨valid,(RegExpWord.compare_iff fresh.ready valid.2
    (Strings.WordPattern.initial _ _)).mpr ⟨h,run⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpWordScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpWordFallback.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpWordFallback.BindingFlow
