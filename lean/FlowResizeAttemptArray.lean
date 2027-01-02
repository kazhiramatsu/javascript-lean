import FlowResizeAttemptRoster

/-! All four combinations of allocation success and failure run with
the same logical and physical intermediate stores. -/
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
variable {p : IteratorAttempt.Program} {e : Element}

def ArraySide (p : IteratorAttempt.Program) (e : Element) :=
  ∀ a b, ∃ z w env middle last, ArrayRun p a b env z w ∧
    ((p.first a).request.receiver = .object owner ∧ (p.second a b z).request.receiver = .object owner) ∧
    (∃ ev ∈ z.events, ∃ fn, ev.call = some fn) ∧ (∃ ev ∈ w.events, ∃ fn, ev.call = some fn) ∧
    Storage (p.first a) e p.setup.capacity (freshBlock e p.setup.capacity) middle ∧
    Storage (p.second a b z) e p.setup.capacity middle last

theorem array_side : (((format e).big = false ∧ Fit e) ∧ ArraySide p e) ↔
    IteratorAttempt.Callback p e := by
  constructor
  · rintro ⟨⟨num,fit⟩,all⟩
    refine ⟨num,?_⟩
    intro a b
    obtain ⟨z,w,env,m,t,step,sample,first,second,left,right⟩ := all a b
    exact ⟨z,w,env,m,t,array_run.mp step,fit,sample,first,second,storage_iff.mp left,storage_iff.mp right⟩
  · intro old
    obtain ⟨_,_,_,_,_,initial⟩ := old.attempts false false
    refine ⟨⟨old.numeric,initial.receiver⟩,?_⟩
    intro a b
    obtain ⟨z,w,env,m,t,s⟩ := old.attempts a b
    exact ⟨z,w,env,m,t,array_run.mpr s.outcomes,s.sample,s.firstCall,s.nextCall,
      storage_iff.mpr s.shrink,storage_iff.mpr s.grow⟩

def ArrayChecked (p : IteratorAttempt.Program) :=
  Setup p ∧ (∀ a b, ∃ z w env, ArrayRun p a b env z w) ∧
    Roster p.setup.capacity (ArraySide p)

theorem array_checked : ArrayChecked p ↔ IteratorAttempt.Passed p := by
  rw [ArrayChecked,setup_iff,roster_iff (goal:=IteratorAttempt.Callback p) (fun _ => array_side)]
  constructor
  · rintro ⟨s,c,h⟩
    refine ⟨s,?_,h⟩
    intro a b; obtain ⟨z,w,x,ok⟩ := c a b
    exact ⟨z,w,x,array_run.mp ok⟩
  · intro old
    refine ⟨old.setup,?_,old.helper⟩
    intro a b; obtain ⟨z,w,x,ok⟩ := old.coverage a b
    exact ⟨z,w,x,array_run.mpr ok⟩

end JsProof.Test262.ResizeAttempts
