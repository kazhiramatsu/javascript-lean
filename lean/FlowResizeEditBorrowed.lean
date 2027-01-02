import FlowResizeEditActions

/-! The borrowed branch preserves an exact per-action path as well as
the endpoint chosen by the source certificate. Their logical memory
is identical, and all addressable final elements agree. -/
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
open IteratorResizeEdit (Effect)
open ForOf.Resize (load)

structure Borrowed (r : Region) (j : Job) (e : Element) (le : Bool)
    (s : Buffer) (b : Block) (t : Buffer) (d : Block) : Prop where
  source : Image e le s b
  command : ∃ w after, w.extra = t ∧ scheduled r s (format e).big j w ∧
    Realized r e le (memory s) b (recipe r s (format e).big j).script w after
  writes : Written r e le s b t d
  final : Image e le t d

theorem borrowed_iff : Borrowed r j e le s b t d ↔ Effect r j e le s b t d := by
  constructor
  · intro ok
    obtain ⟨w,_,same,run,_⟩ := ok.command
    exact ⟨ok.source,(IteratorResizeCallback.length_read ok.source r).symm,
      ⟨w,same,(scheduled_iff ok.source.bound).mp run⟩,written_iff.mp ok.writes,ok.final⟩
  · intro ok
    obtain ⟨w,same,ran,xs⟩ := ok.sequence
    have run := (scheduled_iff (j:=j) ok.source.bound).mpr ⟨ran,xs⟩
    obtain ⟨after,steps⟩ := realize (h:=memory s) ok.source run.2
    exact ⟨ok.source,⟨_,_,same,run,steps⟩,written_iff.mpr ok.bytes,ok.result⟩

theorem observations (ok : Borrowed r j e le s b t d) :
    ∃ w after, w.extra = t ∧
      Trace (Flow.RangeSchedule.invoke (methods r (format e).big) (j.request (format e).big)
        (recipe r s (format e).big j).script.length) (memory s) (.normal (.object owner)) w ∧
      Realized r e le (memory s) b (recipe r s (format e).big j).script w after ∧
      d.size = after.size ∧ ∀ i, i < t.size → load e le i d = load e le i after := by
  obtain ⟨w,after,rfl,run,path⟩ := ok.command
  have img := (replay path).2.2
  exact ⟨w,after,rfl,invocation ok.source.bound run,path,ok.final.size.trans img.size.symm,
    fun i hi => (ok.final.atIndex i hi).trans (img.atIndex i hi).symm⟩

end JsProof.Test262.ResizeEdit
