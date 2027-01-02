import FlowResizeEditSchedule
import FlowResizeEditLedger

/-! Realize the logical walk as a chain of successful actions. Each
one starts from the preceding byte image. The independent whole-call
byte witness need not choose the same representation. -/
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
open Objects.ArrayRange (Action)
open Flow.RangeSchedule (action action_iff walk steps)
open IteratorResizeEdit (actionOk)

inductive Realized (r : Region) (e : Element) (le : Bool) :
    Memory → Block → List Action → Memory → Block → Prop where
  | nil {h : Memory} {b : Block} :
      Image e le h.extra b → Realized r e le h b [] h b
  | next {h u t : Memory} {b c d : Block} {a : Action} {as : List Action} :
      Trace (action (methods r (format e).big) a) h (.normal ()) u →
      Written r e le h.extra b u.extra c → Image e le u.extra c →
      Realized r e le u c as t d → Realized r e le h b (a::as) t d

variable {xs : List Action}

theorem realize (image : Image e le h.extra b)
    (run : Trace (walk (methods r (format e).big) xs) h (.normal ()) w) :
    ∃ d, Realized r e le h b xs w d := by
  rw [Trace,Flow.VM.execution_iff,steps (models r (format e).big)] at run
  induction xs generalizing h b with
  | nil => cases run;exact ⟨_,.nil image⟩
  | cons a as ih =>
    cases run with
    | more first rest =>
      obtain ⟨c,write,after⟩ := actionOk r (format e).big h a first e le b rfl image
      obtain ⟨d,tail⟩ := ih after rest
      exact ⟨d,.next (Flow.VM.execution_iff.mpr ((action_iff (models r (format e).big) a).mpr first))
        (written_iff.mpr write) after tail⟩

theorem replay (path : Realized r e le h b xs w d) :
    Trace (walk (methods r (format e).big) xs) h (.normal ()) w ∧
      Written r e le h.extra b w.extra d ∧ Image e le w.extra d := by
  rw [Trace,Flow.VM.execution_iff,steps (models r (format e).big)]
  induction path with
  | nil clean => exact ⟨.done,⟨_,.nil⟩,clean⟩
  | next first write _ _ ih =>
    obtain ⟨xs,a⟩ := write
    obtain ⟨ys,c⟩ := ih.2.1
    exact ⟨.more ((action_iff (models r (format e).big) _).mp
      (Flow.VM.execution_iff.mp first)) ih.1,⟨_,append a c⟩,ih.2.2⟩

end JsProof.Test262.ResizeEdit
