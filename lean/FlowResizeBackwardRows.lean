import FlowResizeBackwardRun

/-! Consecutive rows share a block, including the exact bytes left
after shrinking. Erasing the store witnesses from a whole trace
returns the original list of search arguments in order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBackward
open TypedRABBackward (Row view)
open IteratorResize (owner span)
open TypedArrayResize (format)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABBackward.Program} {e : Element} {le : Bool} {b t full middle : Block} {r : Row}
  {xs ys : List Row} {h u : Bytes} {n v k : Nat}

def Rows (p : TypedRABBackward.Program) (e : Element) (le : Bool) :
    Block → List Row → Block → Prop
  | b,[],t => b = t
  | b,r::rs,t => ∃ u full middle, Step p e le b r u full middle ∧ Rows p e le u rs t

theorem rows_iff : (∃ t, Rows p e le b xs t) ↔ TypedRABBackward.Steps p e le b xs := by
  constructor
  · induction xs generalizing b with
    | nil => intro _; exact .done
    | cons _ _ ih =>
      rintro ⟨t,u,full,middle,step,rest⟩
      exact .cons (step_iff.mp step) (ih ⟨t,rest⟩)
  · intro h
    induction h with
    | done => exact ⟨_,rfl⟩
    | cons one _ ih =>
      obtain ⟨t,tail⟩ := ih
      exact ⟨t,_,_,_,step_iff.mpr one,tail⟩

theorem trace (path : Rows p e le b xs t) :
    ∃ jobs, jobs.map Prod.fst = xs ∧ Trace (Flow.Series.compile (run p e le) jobs) b () t := by
  induction xs generalizing b with
  | nil => exact ⟨[],rfl,Flow.VM.execution_iff.mpr (Flow.Series.empty.mpr path)⟩
  | cons r xs ih =>
    obtain ⟨u,full,middle,first,rest⟩ := path
    obtain ⟨jobs,eq,more⟩ := ih rest
    exact ⟨(r,middle)::jobs,congrArg (r :: ·) eq,Flow.VM.execution_iff.mpr
      (Flow.Series.cons.mpr ⟨u,run_row first,Flow.VM.execution_iff.mp more⟩)⟩

theorem append :
    Rows p e le b (xs ++ ys) t ↔ ∃ u, Rows p e le b xs u ∧ Rows p e le u ys t := by
  induction xs generalizing b with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun h => ⟨b,rfl,h⟩
    · rintro ⟨u,eq,h⟩
      rw [Rows] at eq
      exact eq ▸ h
  | cons _ _ ih =>
    rw [List.cons_append,Rows]
    constructor
    · rintro ⟨u,f,m,one,more⟩
      obtain ⟨v,head,tail⟩ := ih.mp more
      exact ⟨v,⟨u,f,m,one,head⟩,tail⟩
    · rintro ⟨v,⟨u,f,m,one,head⟩,tail⟩
      exact ⟨u,f,m,one,ih.mpr ⟨v,head,tail⟩⟩

end JsProof.Test262.ResizeBackward
