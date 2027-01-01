import FlowDataViewRangeStep

/-!
An arbitrary prefix hands its exact scope to the suffix. A particular
detach statement exposes the precise before and after states at its
position in the script, even when the same buffer has multiple aliases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewRangeComposition
open Objects Objects.DataViews Flow.Linear DataViewRange
open DataViewFlow (Trace scriptPlan)
open TypedArrayBrands (V)
variable {h t u : State} {s : Statement} {event : Event} {out : Option Event}
  {xs ys p : DataViewRange.Program} {es : List Event} {strict host : Bool}
  {probe : Probe} {ref : BufferRef} {obj : ObjectId}


def program (p : DataViewRange.Program) := scriptPlan statement p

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
      have combined := Runs.cons (statement_iff.mp one) (ih tail)
      cases out <;> exact combined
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

theorem at_cut (ran : Trace (program (xs ++ .detach ref :: ys)) h es t) :
    ∃ first before obj after last, Trace (program xs) h first before ∧
      Trace (cut ref) before obj after ∧ DataViewDetach.Detached before after ref obj ∧
      Trace (program ys) after last t ∧ es = first ++ last := by
  obtain ⟨first,before,rest,pre,more,rfl⟩ := append.mp ran
  obtain ⟨out,after,last,one,tail,rfl⟩ := DataViewFlow.next.mp more
  obtain ⟨obj,rfl,done,valid⟩ := detached one
  exact ⟨first,before,obj,after,last,pre,done,valid,tail,rfl⟩

theorem no_write (ran : Trace (program p) h es t) (seen : event ∈ es) : event.NoWrite :=
  (script_iff.mp ran).no_write seen

theorem unique {more : List Event} (left : Trace (program p) h es t)
    (right : Trace (program p) h more u) : es = more ∧ t = u :=
  (script_iff.mp left).unique (script_iff.mp right)

end JsProof.Test262.DataViewRangeComposition
