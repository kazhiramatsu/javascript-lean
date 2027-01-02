import FlowClassRegExpGuardCommand

/-! Retain every boundary heap across statement composition. As in the
    modifier profile, replay fills inactive slots from the incoming scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGuard.GuardFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open RegExpCore (AnswerId)
open RegExpMatch.AccessFlow (load load_effect)
open StringFlags (Realm Scope)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpContext.ContextFlow (heapCell Plan)

def Trace (r : Realm) (xs : Program) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command xs) r) (Flow.VM.start (.done ()) t)

theorem append {r xs ys t} :
    Trace r (xs ++ ys) t ↔ ∃ u, Trace r xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

theorem sound {r xs t} (run : Trace r xs t) : Ran r xs t := by
  rw [Trace,Flow.VM.execution_iff] at run
  induction xs generalizing r with
  | nil => cases Flow.Series.empty.mp run; exact .nil
  | cons x xs ih =>
    obtain ⟨_,step,rest⟩ := Flow.Series.cons.mp run
    obtain ⟨_,called,checks⟩ := completed step
    exact .cons called checks (ih rest)

theorem replay {r xs t} (done : Ran r xs t) (scope : Scope) :
    ∃ last, Trace {r with scope := scope} xs ⟨t.heap,last⟩ := by
  induction done generalizing scope with
  | nil => exact ⟨scope,Flow.VM.execution_iff.mpr (Flow.Series.empty.mpr rfl)⟩
  | @cons r a xs t x u call checks _ ih =>
    obtain ⟨p,i,h,made,first,_⟩ := call
    obtain ⟨last,rest⟩ := ih (scopeAfter scope i x.source.x.code)
    refine ⟨last,Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr ⟨_,
      step_iff.mpr ⟨p,i,_,a,u.heap,reconstruct made scope,first,checks,rfl⟩,?_⟩)⟩
    exact Flow.VM.execution_iff.mp rest

def Complete (xs : Program) := ∃ t, Trace RegExpModifier.initial xs t

theorem complete_iff {xs} : Complete xs ↔ Verified xs := by
  refine ⟨fun ⟨_,seen⟩ => ⟨_,sound seen⟩,?_⟩
  rintro ⟨t,history⟩
  obtain ⟨scope,run⟩ := replay history RegExpModifier.initial.scope
  exact ⟨⟨t.heap,scope⟩,run⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpGuardScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpGuard.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpGuard.GuardFlow
