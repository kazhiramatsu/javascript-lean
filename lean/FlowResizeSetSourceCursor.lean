import FlowResizeTypedNextRequest
import Test262TypedRABSetSourceAcquire

/-! The legacy iterator observation admits a fresh-result witness
from an unspecified heap. For a value cursor, advancing has no
intervening allocation. Recover the exact result allocation at the
incoming heap, including the complete successor cursor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.Resizable (Block)
open IteratorResize (Region)
open Flow.Linear (machine)
open Flow (Runs)
variable {e : Element} {le : Bool} {r : Region} {b : Block} {w : Witness}
open Objects.Iteration
open Objects.IteratorResult (object Created)
open IteratorResize (Level HeapState layout Answer)
open GeneratorMeta (V)
variable {c : Level} {out : Answer} {v : V} {prior : HeapState}

def next (r : Region) (e : Element) (le : Bool) (b : Block) :=
  Flow.TypedIteration.pull (S:=StringScripts.State) layout (r.record e b)
    (IteratorResize.fetch r e le b)

theorem next_iff :
    Runs machine (next r e le b) c (.normal out.1) out.2 ↔
      IteratorResize.request r e le b c = some (.normal out) :=
  Flow.TypedIteration.pull_iff

theorem selected (cc : Level) {x : V} {done : Bool}
    (seen : Created prior layout.object v false (Indexed.emit layout cc x done).1
      (Indexed.emit layout cc x done).2.heap) : x = v ∧ done = false := by
  have actual := (Indexed.emitted layout cc x done).2
  have same := Option.some.inj (actual.2.1.symm.trans seen.2.1)
  have val := congrArg (fun obj => obj.own Objects.IteratorResult.valueKey) same
  have endBit := congrArg (fun obj => obj.own Objects.IteratorResult.doneKey) same
  change some (Objects.Descriptor.fresh x) = some (Objects.Descriptor.fresh v) at val
  change some (Objects.Descriptor.fresh (.primitive (.flag done))) =
    some (Objects.Descriptor.fresh (.primitive (.flag false))) at endBit
  exact ⟨(Objects.Descriptor.data.inj (Option.some.inj val)).1,
    Values.Datum.flag.inj (Objects.Value.primitive.inj
      (Objects.Descriptor.data.inj (Option.some.inj endBit)).1)⟩

theorem value_step {cells : Indexed.Cells} (kind : c.cursor.kind = .value)
    (step : Indexed.Step (Indexed.fromView layout w cells) c out)
    (seen : Created prior layout.object v false out.1 out.2.heap) :
    out = Indexed.emit layout (Indexed.advance c c.cursor.index) v false := by
  cases step with
  | completed _ => cases (selected c seen).2
  | exhausted _ _ _ _ => cases (selected _ seen).2
  | @emit addr n u x z live len bound before pick =>
    rw [kind] at pick
    cases pick with
    | value read =>
      dsimp only [Indexed.fromView] at len read
      by_cases ok : addr = w.id
      · rw [ite_eq_left ok] at len read
        cases hw : w.length <;> rw [hw] at len <;> cases len
        cases he : cells c.cursor.index <;> rw [he] at read <;> cases read
        rw [(selected _ seen).1]
        rfl
      · rw [ite_eq_right ok] at len
        cases len

theorem exact_value (kind : c.cursor.kind = .value)
    (got : Runs machine (next r e le b) c (.normal out.1) out.2)
    (seen : Created prior layout.object v false out.1 out.2.heap) :
    out = Indexed.emit layout (Indexed.advance c c.cursor.index) v false := by
  have ok := (next_iff (out:=out)).mp got
  unfold IteratorResize.request Indexed.viewNext at ok
  cases src : c.cursor.source <;> rw [src] at ok
  · cases ok; cases (selected c seen).2
  · dsimp only at ok
    split at ok
    · split at ok
      · cases ok
      · cases hx : Indexed.next
          (Indexed.fromView layout (r.record e b) (IteratorResize.fetch r e le b)) c <;>
          rw [hx] at ok <;> cases ok
        exact value_step kind (Indexed.step_iff.mp hx) seen
    · cases ok

end JsProof.Test262.ResizeSetSource
