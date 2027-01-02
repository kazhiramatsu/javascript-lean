import FlowResizeLengthCycleStep

/-! Resize, then execute a whole round over the new block. Its
successor is the very block inspected by the next resize command. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResizeLength
open TypedRABLength (Shape View Check Body Amount Round Example)
open Objects.TypedArrays (Element)
open TypedArrayBrands (number)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (projection Visits visits_iff)
open Flow.Linear (Code machine effect require require_iff fetch ask ask_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {s : Shape} {v : View} {n w k offset maximum : Nat}
  {saved : Option Nat} {a : Amount} {off enabled : Bool} {body : Body}
  {q : Check} {xs : List Check} {rs : List Round}
open Objects.Resizable (Block)
open TypedResizeComposition (adjust adjust_iff)
open TypedRABLength (Steps)
variable {b t : Block} {more : List Round}

def Rounds (v : View) (enabled : Bool) : Block → List Round → Block → Prop
  | b,[],t => b = t
  | b,row::rs,t =>
    ∃ u, Trace (adjust bufferId (row.size.eval v.start) true) b true u ∧
      Sampled v enabled u.size row.body ∧ Rounds v enabled u rs t

theorem rounds_iff : (∃ t, Rounds v enabled b rs t) ↔ Steps v enabled b rs := by
  induction rs generalizing b with
  | nil =>
    exact ⟨fun _ => .done,fun _ => ⟨b,rfl⟩⟩
  | cons row rs ih =>
    constructor
    · rintro ⟨t,u,resize,seen,tail⟩
      exact .step (adjust_iff.mp resize) (sampled_iff.mp seen) (ih.mp ⟨t,tail⟩)
    · intro old
      cases old with
      | step resize seen rest =>
        obtain ⟨t,tail⟩ := ih.mpr rest
        exact ⟨t,_,adjust_iff.mpr resize,sampled_iff.mpr seen,tail⟩

theorem trace (ran : Rounds v enabled b rs t) :
    Trace (Flow.Series.compile (step v enabled) rs) b () t := by
  rw [Trace,Flow.VM.execution_iff]
  induction rs generalizing b with
  | nil => exact Flow.Series.empty.mpr ran
  | cons row rs ih =>
    obtain ⟨u,resize,seen,tail⟩ := ran
    exact Flow.Series.cons.mpr ⟨u,step_runs resize seen,ih tail⟩

theorem append :
    Rounds v enabled b (rs ++ more) t ↔
      ∃ u, Rounds v enabled b rs u ∧ Rounds v enabled u more t := by
  induction rs generalizing b with
  | nil =>
    rw [List.nil_append]
    exact ⟨fun h => ⟨b,rfl,h⟩,fun ⟨u,eq,h⟩ => by cases (show b = u from eq);exact h⟩
  | cons row rs ih =>
    rw [List.cons_append,Rounds]
    constructor
    · rintro ⟨u,resized,seen,tail⟩
      obtain ⟨mid,left,right⟩ := ih.mp tail
      exact ⟨mid,⟨u,resized,seen,left⟩,right⟩
    · rintro ⟨mid,⟨u,resized,seen,left⟩,right⟩
      exact ⟨u,resized,seen,ih.mpr ⟨mid,left,right⟩⟩

end JsProof.Test262.ResizeLength
