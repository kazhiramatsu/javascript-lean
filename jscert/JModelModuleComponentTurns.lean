import JModelModuleLogic
import JModelModuleStep
import FlowLinear
import Test262ModuleComponentRun

/-!
Keep each intermediate promise queue, from startup to consumption
of both dynamic results. The two delivery orders share the same
observable turns. The final inspection checks the unhandled set too.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComponentTurns

attribute [local congr] ModuleLogic.witness ModuleLogic.next
open Test262 Test262.ModuleComponent
open Queue (Q Turn setup dispatch complete deliver inspect)
open Flow.Linear (machine)
open Flow (Runs)
variable {a b : Bool} {p : ModuleComponent.Program} {t : Stage}

def Move {S : Type} (f : S → Option S) (s t : S) :=
  Runs machine (ModuleStep.changeState f) (s,()) () (t,())

theorem move_iff {S} {f : S → Option S} {s t} : Move f s t ↔ f s = some t := by
  rw [Move,ModuleStep.step,and_iff_left rfl]

def Reactions (already lastFirst : Bool) :=
  ∃ q u v w t, setup already = some q ∧ Move dispatch q u ∧ Move Queue.complete u v ∧
    Move (fun i => deliver i lastFirst) v w ∧ Move (fun i => inspect i lastFirst) w t ∧
    t.queue.isEmpty = true ∧ t.unhandled.isEmpty = true

def turns : List Turn := [.synchronous,.release,.resumed,.ancestors,.inspected]

theorem reactions_iff : Reactions a b ↔ Queue.trace a b = some turns := by
  simp only [Reactions,move_iff]
  unfold Queue.trace
  constructor
  · rintro ⟨_,_,_,_,_,h,i,j,k,l,m,n⟩
    simp only [h,i,j,k,l,m,n,Option.bind_eq_bind,Option.bind,Bool.and_self]
    rfl
  · intro h
    obtain ⟨q,first,u⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨r,second,v⟩ := Objects.Assign.bind_some_iff.mp u
    obtain ⟨s,third,w⟩ := Objects.Assign.bind_some_iff.mp v
    obtain ⟨t,fourth,z⟩ := Objects.Assign.bind_some_iff.mp w
    obtain ⟨x,fifth,y⟩ := Objects.Assign.bind_some_iff.mp z
    refine ⟨q,r,s,t,x,first,second,third,fourth,fifth,?_⟩
    by_cases ok : (x.queue.isEmpty && x.unhandled.isEmpty) = true
    · exact Bool.and_eq_true_iff.mp ok
    · simp [guard,ok] at y; cases y

theorem settled (a b : Bool) : Reactions a b := reactions_iff.mpr (Queue.sameTurns a b)

def Visit (p : ModuleComponent.Program) (xs : List Turn) (s t : Stage) :=
  Runs machine (ModuleStep.walk (fun j => ModuleStep.changeState (fun s => advance p s j)) xs)
    (s,()) () (t,())

theorem visit_iff {xs s} : Visit p xs s t ↔ xs.foldlM (advance p) s = some t := by
  have each (j : Turn) : ModuleStep.Models (machine (W := Stage × Unit))
      (ModuleStep.changeState (fun s => advance p s j)) (fun s => advance p s j) :=
    ModuleStep.step
  rw [Visit,ModuleStep.walk_iff each,and_iff_left rfl]

theorem completed_iff : (Reactions a b ∧ Visit p turns .linked t) ↔ ModuleComponent.run p a b = some t := by
  rw [ModuleComponent.run,Queue.sameTurns,visit_iff,and_iff_right (settled a b)]
  rfl

end JsProof.JSCert.Registered.ComponentTurns
