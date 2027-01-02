import FlowForOfEngine

/-!
An unbounded VM trace has exactly one request per pull. Its final answer
records the cause separately from the completion. All successful prefixes
and the unique final step project to the original relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Exit Fault ReturnMethod ReturnResult Cleanup)
variable {S : Type} {s t : S}
open ForOf (Engine Pull Cause Progress Final Scalar)
open Flow.LinearRecurrence (Decision Path resume)
variable {a : Actions S} {m : Engine S} {labels : List String} {v : Scalar} {q : Head}
  {n k : Nat} {r : Final S}


abbrev Execution (a : Actions S) (labels : List String) (n : Nat) (v : Scalar)
    (s : S) (r : Final S) :=
  Flow.LinearRecurrence.Trace (step a labels) (resume (.inr v)) s n (r.why,r.exit) r.state

theorem lift (model : Models a m) (h : ForOf.Execution m labels n v s r) :
    Flow.LinearRecurrence.Path (step a labels) (.inr v) s n (r.why,r.exit) r.state := by
  induction h with
  | halt stop =>
    exact .next ((step_eq model ..).trans (congrArg (fun p => some (pack p)) stop)) .done
  | more tick _ ih =>
    exact .next ((step_eq model ..).trans (congrArg (fun p => some (pack p)) tick)) ih

theorem project (model : Models a m)
    (h : Flow.LinearRecurrence.Path (step a labels) (.inr v) s n (r.why,r.exit) r.state) :
    ForOf.Execution m labels n v s r := by
  induction n generalizing s v with
  | zero => cases h
  | succ n ih =>
    cases h with
    | @next _ _ decision u _ _ _ hit tail =>
      have eq := (step_iff model).mp (trace_iff.mpr hit)
      cases decision with
      | inl out =>
        cases tail
        exact .halt eq
      | inr prior => exact .more eq (ih tail)

theorem execution_iff (model : Models a m) :
    Execution a labels n v s r ↔ ForOf.Execution m labels n v s r := by
  rw [Execution,Flow.LinearRecurrence.resume_iff]
  exact ⟨project model,lift model⟩

theorem unique {b : Actions S} {other : Final S} (first : Models a m) (second : Models b m)
    (one : Execution a labels n v s r) (two : Execution b labels k v s other) :
    n = k ∧ r = other :=
  ((execution_iff first).mp one).unique ((execution_iff second).mp two)

theorem last_iff (model : Models a m) :
    Execution a labels n v s r ↔
      ∃ k w z, n = k+1 ∧ ForOf.Prefix m labels k v s w z ∧ ForOf.Last m labels w z r :=
  (execution_iff model).trans ForOf.execution_iff

theorem suppressed (model : Models a m) (ran : Execution a labels n v s r) {error : Fault}
    (pending : r.why = .closed (.raised error)) :
    r.exit = .raised error ∧
    ∃ k w z x y item, n = k+1 ∧ ForOf.Prefix m labels k v s w z ∧
      Trace a.pull z (.item item) x ∧ Trace (a.body item) x (.raised error) y ∧
      r.state = (m.cleanup.close ForOf.blank y).2 := by
  obtain ⟨eq,k,w,z,x,y,item,size,front,pull,body,store⟩ :=
    ((execution_iff model).mp ran).suppression pending
  exact ⟨eq,k,w,z,x,y,item,size,front,
    trace_iff.mpr ((model.pull z).trans (congrArg some pull)),
    trace_iff.mpr ((model.body item x).trans (congrArg some body)),store⟩

theorem cut :
    Execution a labels (n+k) v s r ↔
      ∃ decision u, Flow.LinearRecurrence.Prefix (step a labels) (.inr v) s n decision u ∧
        Flow.LinearRecurrence.Trace (step a labels) (resume decision) u k
          (r.why,r.exit) r.state :=
  Flow.LinearRecurrence.cut

end JsProof.Test262.ForOfComposition
