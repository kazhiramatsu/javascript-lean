import FlowDataViewBytesStep
import Test262DataViewByteTrace

/-!
Programs compose at an exact intermediate world. Keeping silent
transitions lets a reported event be localized to a single source action,
with the pre- and post-worlds at that occurrence even for repeated events.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBytesComposition
open Objects Objects.DataViews Flow.Linear DataViewBytes
open DataViewFlow (Trace scriptPlan)
open DataViewRange (State Hook)
variable {h t u : World} {s : State} {act : DataViewBytes.Action} {event : Event} {out : Option Event}
  {xs ys p : DataViewBytes.Program} {es pre post : List Event} {strict : Bool}
  {source : DataViewBytes.Source} {a : Access} {w : Update} {v : V}


def program (p : DataViewBytes.Program) := scriptPlan statement p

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

theorem unique {more : List Event} (left : Trace (program p) h es t)
    (right : Trace (program p) h more u) : es = more ∧ t = u :=
  (script_iff.mp left).unique (script_iff.mp right)

def At (p : DataViewBytes.Program) (h : World) (pre : List Event)
    (before : World) (e : Event) (after : World) (post : List Event) (t : World) :=
  ∃ xs act ys, p = xs ++ act::ys ∧ Trace (program xs) h pre before ∧
    Trace (statement act) before (some e) after ∧ Trace (program ys) after post t

theorem at_iff :
    Trace (program p) h (pre ++ event::post) t ↔
      ∃ before after, At p h pre before event after post t := by
  constructor
  · induction p generalizing h pre with
    | nil =>
      intro empty
      have bad := (DataViewFlow.empty.mp empty).1
      cases pre <;> cases bad
    | cons command tail ih =>
      intro whole
      obtain ⟨out,mid,more,one,rest,eq⟩ := DataViewFlow.next.mp whole
      cases out with
      | none =>
        change pre ++ event::post = more at eq
        subst more
        obtain ⟨b,a,xs,cmd,ys,rfl,left,step,right⟩ := ih rest
        exact ⟨b,a,command::xs,cmd,ys,rfl,DataViewFlow.next.mpr
          ⟨_,_,_,one,left,rfl⟩,step,right⟩
      | some e =>
        cases pre with
        | nil =>
          cases eq
          exact ⟨h,mid,[],command,tail,rfl,DataViewFlow.empty.mpr ⟨rfl,rfl⟩,one,rest⟩
        | cons x first =>
          cases eq
          obtain ⟨b,a,xs,cmd,ys,rfl,left,step,right⟩ := ih rest
          exact ⟨b,a,command::xs,cmd,ys,rfl,DataViewFlow.next.mpr
            ⟨_,_,_,one,left,rfl⟩,step,right⟩
  · rintro ⟨b,a,xs,cmd,ys,rfl,left,one,right⟩
    exact append.mpr ⟨_,_,event::post,left,DataViewFlow.next.mpr ⟨_,_,_,one,right,rfl⟩,rfl⟩

end JsProof.Test262.DataViewBytesComposition
