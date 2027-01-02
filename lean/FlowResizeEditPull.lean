import FlowResizeEditCursor

/-! For the full fixed reader a return with done=true can only occur
at exhaustion. A produced value must be the current cell. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeEdit
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory base ops)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
open IteratorResize (Produced Row Answer Level here layout pull request yielded exhausted)
open IteratorResizeEdit (fixed)
open Objects.Iteration
variable {x : Row} {i : Nat} {cursor : Level} {a : Answer}

theorem next_item (image : Image e le s b) (live : i < s.size) (cursor : Level) :
    ∃ a, Produced (fixed s.size) e le b (here cursor.heap .value i) (.item (s.cell i)) a := by
  apply yielded image
  rw [IteratorResize.pull,fixed_length]
  dsimp only
  rw [ite_eq_left live]
  change IteratorResize.Pull.yield (.item (s.cell (0+i))) = _
  rw [Nat.zero_add]

theorem ended (image : Image e le s b) (atIndex : cursor = here cursor.heap .value i)
    (done : request (fixed s.size) e le b cursor =
      some (.normal (Indexed.finish layout (Indexed.stopped cursor)))) : s.size ≤ i := by
  apply Nat.le_of_not_lt
  intro live
  obtain ⟨_,step⟩ := next_item image live cursor
  rw [← atIndex] at step
  exact distinct step done

theorem emitted_item (image : Image e le s b) (atIndex : cursor = here cursor.heap .value i)
    (read : Produced (fixed s.size) e le b cursor x a) :
    i < s.size ∧ ∃ m, x = .item m ∧ Values.Number.ofNat m = .ofNat (s.cell i) := by
  by_cases live : i < s.size
  · obtain ⟨_,step⟩ := next_item image live cursor
    rw [← atIndex] at step
    exact ⟨live,same_item step read⟩
  · have stopped : pull s (fixed s.size) i .value = .done := by
      rw [IteratorResize.pull,fixed_length]
      dsimp only
      rw [ite_eq_right live]
    have done := exhausted image stopped cursor.heap
    rw [← atIndex] at done
    exact (distinct read done).elim

end JsProof.Test262.ResizeEdit
