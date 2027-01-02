import FlowResizeIterationJournal

/-! Characterize the full physical trace, including a terminal failure
immediately after shrinking. No result object is fabricated on failure. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeIteration
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
variable {e : Element} {le : Bool} {p : IteratorResize.Plan}
  {s t : IteratorResize.State} {b c : Block} {w u : Level} {out : Answer}
  {x : Row} {z : Final} {exit : IteratorResize.Exit} {fuel : Nat}

def Physical (e : Element) (le : Bool) (p : IteratorResize.Plan)
    (s : IteratorResize.State) (b : Block) (w : Level) (z : Final) (c : Block) :=
  ∃ rows j u, DataViewFlow.Trace (drive e le p rows) (s,b,w) j (z.2,c,u) ∧
    Reports p.kind s.index rows j z.1

theorem physical_iff : Physical e le p s b w z c ↔ IteratorResize.Trace e le p s b w z c := by
  constructor
  · rintro ⟨xs,j,u,run,recorded⟩
    obtain ⟨exit,t⟩ := z
    change Reports _ _ _ _ exit at recorded
    induction xs generalizing s b w j with
    | nil =>
      obtain ⟨ans,seen,rfl,eq⟩ := last.mp run
      cases eq
      cases recorded with
      | failed cursor => exact .failed cursor seen
      | ended cursor => exact .ended cursor seen
    | cons x xs ih =>
      obtain ⟨ans,y,d,tail,read,move,rest,rfl⟩ := more.mp run
      cases recorded with
      | more cursor pos fields reports =>
        rw [← after_transfer move] at reports
        exact .next cursor ⟨read,pos,fields⟩ move (ih tail rest reports)
  · intro trace
    induction trace with
    | failed cursor fault =>
      exact ⟨[],_,_,last.mpr ⟨_,fault,rfl,rfl⟩,.failed cursor⟩
    | ended cursor done =>
      exact ⟨[],_,_,last.mpr ⟨_,done,rfl,rfl⟩,.ended cursor⟩
    | next cursor item body _ ih =>
      obtain ⟨xs,j,u,ran,reports⟩ := ih
      rw [after_transfer body] at reports
      exact ⟨_::xs,_,u,more.mpr ⟨_,_,_,_,item.step,body,ran,rfl⟩,
        .more cursor item.position item.fields reports⟩

end JsProof.Test262.ResizeIteration
