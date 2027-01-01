import FlowAsyncPromiseMethodReaction
import FlowLinearIsolate
import FlowSeries
import Test262AsyncGeneratorGetterTask

/-!
The native resolve/reject pair, adoption and forwarding use precisely
the PromiseMethod VM programs. Generator-specific work is interleaved
with those native commands on the same store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGetterComposition
open AsyncGeneratorGetter
open PromiseMethod (World Job)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open PromiseMethodComposition (Changes change update)
abbrev Context := AsyncGeneratorGetter.State
abbrev Packet := AsyncGeneratorGetter.Plan

def command : AsyncGeneratorGetter.Op → Code World Unit
  | .alloc => change PromiseMethod.World.allocate
  | .call cap r => PromiseMethodComposition.attempt cap r
  | .on source cap link => update fun w => w.listen source cap.dest (.reaction cap link)
  | .check ok => change fun w => w.check ok
  | .native j => PromiseMethodComposition.handle j

theorem command_exact (w : World) (op : AsyncGeneratorGetter.Op) :
    Changes (command op) w (op.act w) := by
  cases op with
  | alloc | check => exact Changes.change _
  | on => exact Changes.update _
  | call => exact PromiseMethodComposition.attempt_exact _ _ _
  | native => exact PromiseMethodComposition.handle_exact _ _

def sequence (ops : Ops) := Flow.Series.compile command ops

theorem exact_ops (w : World) (ops : Ops) :
    Changes (sequence ops) w (execute w ops) := by
  unfold sequence
  induction ops generalizing w with
  | nil => exact Changes.done
  | cons op rest ih => exact Changes.thenDo (command_exact w op) ih

theorem sequence_eq (ops : Ops) (w : World) :
    effect (sequence ops) w = (execute w ops).map (Prod.mk ()) :=
  Flow.Linear.saved_eq w fun _ => exact_ops w ops

theorem sequence_append {xs ys : Ops} {s t : World} :
    Runs machine (sequence (xs ++ ys)) s () t ↔
    ∃ mid, Runs machine (sequence xs) s () mid ∧ Runs machine (sequence ys) mid () t :=
  Flow.Series.append

theorem segment {ops : Ops} {s t : World} (h : Runs machine (sequence ops) s () t) :
    PromiseMethod.Segment s t := executed ((exact_ops s ops).mp h)

def install (payload : Packet) : Code Context Unit :=
  .read fun s =>
    (isolate s.world (sequence payload.2)).bind fun out =>
      .write ⟨out.2,payload.1⟩ (.done ())

end JsProof.Test262.AsyncGetterComposition
