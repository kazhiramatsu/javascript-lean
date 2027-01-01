import FlowDataViewBytesScript

/-!
A position in the visible event trace splits the VM execution at a
particular action. The capacity and prior history used below belong to
its actual worlds. Read values hold for every admissible choice of NaN
encoding, even when a different alias supplied an earlier write.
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


variable {before after : World} {pick : Encoding}

theorem history (ran : Trace (program p) h es t) : t.writes = advance es h.writes :=
  (script_iff.mp ran).effects.final

theorem position (loc : At p h pre before event after post t) :
    before.writes = advance pre h.writes ∧
    after.writes = event.commit before.writes ∧
    event.Valid after.scope before.writes ∧ t.writes = advance post after.writes := by
  obtain ⟨_,_,_,_,left,one,right⟩ := loc
  exact ⟨history left,(observed one).1,(observed one).2,history right⟩

theorem extends_history (loc : At p h pre before event after post t)
    (seen : w ∈ before.writes) : w ∈ t.writes := by
  obtain ⟨_,_,_,_,_,one,right⟩ := loc
  apply (script_iff.mp right).effects.includes
  rw [(observed one).1]
  cases event with
  | wrote => exact .tail _ seen
  | _ => exact seen

theorem read_at (loc : At p h pre before (.read a v) after post t)
    (allowed : Admits pick t.writes) :
    InBounds after.scope a ∧ a.op.write = false ∧ after.writes = before.writes ∧
    a.op.format.decode (a.span.read (replay pick before.writes)) = v := by
  obtain ⟨_,unchanged,⟨inRange,no,seen⟩,_⟩ := position loc
  have valid : Admits pick before.writes :=
    fun w present => allowed w (extends_history loc present)
  exact ⟨inRange,no,unchanged,inspect_exact valid seen⟩

theorem read_uniform {left right : Encoding}
    (loc : At p h pre before (.read a v) after post t)
    (l : Admits left t.writes) (r : Admits right t.writes) :
    a.op.format.decode (a.span.read (replay left before.writes)) =
      a.op.format.decode (a.span.read (replay right before.writes)) :=
  (read_at loc l).2.2.2.trans (read_at loc r).2.2.2.symm

theorem write_at (loc : At p h pre before (.wrote a w) after post t) :
    InBounds after.scope a ∧ a.update = some w ∧ w.Valid ∧
    after.writes = w::before.writes ∧ w ∈ t.writes ∧
    ∀ pick, Stores a.span (pick w) (replay pick before.writes) (replay pick after.writes) := by
  obtain ⟨_,same,⟨live,updated⟩,_⟩ := position loc
  change after.writes = w::before.writes at same
  obtain ⟨_,span,_,valid,_⟩ := Access.updated updated
  obtain ⟨_,_,_,_,_,_,right⟩ := loc
  refine ⟨live,updated,valid,same,(script_iff.mp right).effects.includes ?_,fun pick => ?_⟩
  · rw [same]; exact .head _
  · rw [same,← span]
    exact recorded ..

theorem failure_at {why : Failure} (loc : At p h pre before (.failed why) after post t) :
    after.writes = before.writes := (position loc).2.1

end JsProof.Test262.DataViewBytesComposition
