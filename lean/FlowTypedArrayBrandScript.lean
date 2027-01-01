import FlowTypedArrayBrandStep

/-!
The VM and statement relation agree on the full event sequence and
the final heap. In particular a SameValue assertion has a cut between
its actual and expected expressions at the post-call store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayBrandComposition
open Objects Flow.Linear TypedArrayBrands
open DataViewFlow (Trace scriptPlan allocate buffer assignName)
variable {h t u : Store} {args more : List Atom} {actuals : List V} {v base : V}
  {r : Ref} {kind : Dispatch} {probe : Probe} {event : Observation}
  {s : Statement} {out : Option Observation} {xs ys p : TypedArrayBrands.Program}
  {es : List Observation} {strict : Bool}


def program (p : TypedArrayBrands.Program) := scriptPlan statement p

theorem script_iff : Trace (program p) h es t ↔ Runs h p es t := by
  unfold program
  constructor
  · induction p generalizing h es with
    | nil =>
      intro done
      obtain ⟨rfl,rfl⟩ := DataViewFlow.empty.mp done
      exact .nil
    | cons s rest ih =>
      intro whole
      obtain ⟨out,mid,more,one,tail,rfl⟩ := DataViewFlow.next.mp whole
      have both := Runs.cons (statement_iff.mp one) (ih tail)
      cases out <;> exact both
  · intro all
    induction all with
    | nil => exact DataViewFlow.empty.mpr ⟨rfl,rfl⟩
    | @cons _ _ out _ _ _ _ head _ ih =>
      apply DataViewFlow.next.mpr
      refine ⟨_,_,_,statement_iff.mpr head,ih,?_⟩
      cases out <;> rfl

theorem append :
    Trace (program (xs ++ ys)) h es t ↔
      ∃ first mid last, Trace (program xs) h first mid ∧
        Trace (program ys) mid last t ∧ es = first ++ last :=
  DataViewFlow.split

theorem unique {other : List Observation}
    (x : Trace (program p) h es t) (y : Trace (program p) h other u) :
    es = other ∧ t = u := (script_iff.mp x).deterministic (script_iff.mp y)

theorem same_at {expected : Atom} :
    Trace (program (xs ++ .same probe expected :: ys)) h es t ↔
      ∃ first before v mid after last, Trace (program xs) h first before ∧
        Trace (observe probe) before (.returned v) mid ∧ Trace (atom expected) mid v after ∧
        Trace (program ys) after last t ∧ es = first ++ .returned v::last := by
  constructor
  · intro done
    obtain ⟨first,before,tail,left,rest,rfl⟩ := append.mp done
    obtain ⟨_,_,_,check,right,rfl⟩ := DataViewFlow.next.mp rest
    cases statement_iff.mp check with
    | same actual expected =>
      refine ⟨first,before,_,_,_,_,left,observe_iff.mpr actual,?_,right,rfl⟩
      rw [Trace,trace_iff,atom_eq]
      exact expected
  · rintro ⟨first,before,v,mid,after,last,left,actual,expected,right,rfl⟩
    rw [Trace,trace_iff,atom_eq] at expected
    have one := statement_iff.mpr (.same (observe_iff.mp actual) expected)
    exact append.mpr ⟨first,before,.returned v::last,left,
      DataViewFlow.next.mpr ⟨_,_,_,one,right,rfl⟩,rfl⟩

end JsProof.Test262.TypedArrayBrandComposition
