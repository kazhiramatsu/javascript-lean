import FlowResizeAttemptRoster

/-! The typed helper additionally determines whether a missing selected
value must be encoded as a floating or an integer result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open IteratorResize (owner)
open TypedArrayResize (format)
open TypedArrayFamily (Family floats)
open TypedRABAttempt (floating)
variable {p : TypedRABAttempt.Program} {e : Element}

def TypedSide (p : TypedRABAttempt.Program) (e : Element) :=
  (∀ half, e ∈ Family.numeric.elements half → (floating e = true ↔ e ∈ floats half)) ∧
  ∀ a b, ∃ z w env middle last, TypedRun p a b env z w ∧
    ((p.first a).request.receiver = .object owner ∧ (p.second a b z).request.receiver = .object owner) ∧
    Executed (p.first a) e p.setup.capacity (freshBlock e p.setup.capacity) middle z ∧
    Executed (p.second a b z) e p.setup.capacity middle last w

theorem typed_side (ok : Ready p.core) : (((format e).big = false ∧ Fit e) ∧ TypedSide p e) ↔
    TypedRABAttempt.Callback p e := by
  constructor
  · rintro ⟨⟨num,fit⟩,classify,all⟩
    refine ⟨num,classify,?_⟩
    intro a b
    obtain ⟨z,w,env,m,t,step,sample,left,right⟩ := all a b
    exact ⟨z,w,env,m,t,(typed_run ok).mp step,fit,sample,(executed_iff num).mp left,
      (executed_iff num).mp right⟩
  · intro old
    obtain ⟨_,_,_,_,_,initial⟩ := old.attempts false false
    refine ⟨⟨old.numeric,initial.receiver⟩,old.classifier,?_⟩
    intro a b
    obtain ⟨z,w,env,m,t,s⟩ := old.attempts a b
    exact ⟨z,w,env,m,t,(typed_run ok).mpr s.outcomes,s.sample,(executed_iff old.numeric).mpr s.shrink,
      (executed_iff old.numeric).mpr s.grow⟩

def TypedChecked (p : TypedRABAttempt.Program) :=
  Setup p.core ∧ (∀ a b, ∃ z w env, TypedRun p a b env z w) ∧
    Roster p.setup.capacity (TypedSide p)

theorem typed_checked : TypedChecked p ↔ TypedRABAttempt.Passed p := by
  rw [TypedChecked,setup_iff]
  constructor
  · rintro ⟨s,c,h⟩
    refine ⟨s,?_,(roster_iff (goal:=TypedRABAttempt.Callback p) (fun _ => typed_side s)).mp h⟩
    intro a b; obtain ⟨z,w,x,run⟩ := c a b
    exact ⟨z,w,x,(typed_run s).mp run⟩
  · intro old
    refine ⟨old.setup,?_,(roster_iff (fun _ => typed_side old.setup)).mpr old.helper⟩
    intro a b; obtain ⟨z,w,x,run⟩ := old.coverage a b
    exact ⟨z,w,x,(typed_run old.setup).mpr run⟩

end JsProof.Test262.ResizeAttempts
