import FlowClassConcatStatement
import FlowClassConcatStop

/-! Both harness modes carry the same realm across a split. Concatenation
    and element assertions can share an arbitrary intermediate heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ConcatScripts.ConcatFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect load load_effect)
open SearchEffects (bindName matchesError project)

def Path (h : Realm) (ss : List Statement) (t : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command ss) h)
    (Flow.VM.start (.done ()) t)

theorem append {h xs ys t} :
    Path h (xs ++ ys) t ↔ ∃ mid, Path h xs mid ∧ Path mid ys t :=
  Flow.Series.trace_append

theorem path_iff {h ss t} : Path h ss t ↔ Sequence h ss t :=
  (Flow.Linear.Commands.series_trace (walk := execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) ss).trans (execute_iff h ss t)

theorem checkpoint {h xs ys t mid} (head : execute h xs = some mid) :
    Path h (xs ++ ys) t ↔ Path h xs mid ∧ Path mid ys t := by
  rw [append]
  constructor
  · rintro ⟨u,first,last⟩
    cases Option.some.inj (head.symm.trans ((execute_iff h xs u).mpr (path_iff.mp first)))
    exact ⟨first,last⟩
  · exact fun both => ⟨mid,both⟩

def Checked (withCompare : Bool) (ss : List Statement) : Prop :=
  admitted withCompare ss = true ∧ ∃ t, Path initial ss t

theorem checked_iff {withCompare ss} : Checked withCompare ss ↔ Completes withCompare ss := by
  constructor
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,t,path_iff.mp ran⟩
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,t,path_iff.mpr ran⟩

theorem split {withCompare ss mid} (head : execute initial (before ss) = some mid) :
    Checked withCompare ss ↔ admitted withCompare ss = true ∧
      ∃ t, Path initial (before ss) mid ∧ Path mid (after ss) t := by
  have full : before ss ++ after ss = ss := List.take_append_drop _ _
  constructor
  · rintro ⟨ok,t,ran⟩
    rw [← full] at ran
    exact ⟨ok,t,(checkpoint head).mp ran⟩
  · rintro ⟨ok,t,ran⟩
    refine ⟨ok,t,?_⟩
    rw [← full]
    exact (checkpoint head).mpr ran

def Pass (withCompare strictMode : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (ArrayLines.lexCut a b) strictMode effective ts ∧
    parse ts = some ss ∧ ss ≠ [] ∧ Checked withCompare ss

theorem pass_iff {withCompare strictMode effective} :
    Pass withCompare strictMode effective ↔ ConcatScripts.Pass withCompare strictMode effective := by
  constructor
  · rintro ⟨a,b,ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,ne,checked_iff.mp ran⟩
  · rintro ⟨a,b,ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,ne,checked_iff.mpr ran⟩

end JsProof.Test262.ConcatScripts.ConcatFlow
