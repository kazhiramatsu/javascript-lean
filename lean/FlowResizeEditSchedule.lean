import FlowResizeEditHooks

/-! Extract the actual receiver, script and precise amount of work
from the borrowed call. The VM checks the receiver's initial length
before running its actions in order on that very store. -/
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
open Flow.RangeSchedule (prepare prepare_iff walk steps invoke invoke_iff)
open Objects.ArrayRange (Executes)
open IteratorResizeEdit (prepared)

def recipe (r : Region) (s : Buffer) (big : Bool) (j : Job) := j.plan big (cells r s)

def scheduled (r : Region) (s : Buffer) (big : Bool) (j : Job) (t : Memory) :=
  let p := recipe r s big j
  Trace (prepare (methods r big) (j.request big)) (memory s) (.normal p) (memory s) ∧
    Trace (walk (methods r big) p.script) (memory s) (.normal ()) t

theorem receiver : (recipe r s big j).answer = .object owner := by
  cases j with
  | fill _ args => cases args <;> rfl
  | copy | reverse => rfl

theorem scheduled_iff (small : s.size ≤ 8) :
    scheduled r s big j w ↔
      Executes (ops r big) (memory s) (j.request big)
        (.normal (.object owner),w) (recipe r s big j).script.length ∧
      Objects.ArrayRange.Steps (ops r big) (memory s) (recipe r s big j).script (.normal (),w) := by
  unfold scheduled
  dsimp only
  rw [Trace,Flow.VM.execution_iff,prepare_iff (models r big),Trace,Flow.VM.execution_iff,
    steps (models r big)]
  constructor
  · rintro ⟨start,actions⟩
    have whole := Executes.ready start actions
    dsimp only [Objects.Outcome.map] at whole
    rw [receiver] at whole
    exact ⟨whole,actions⟩
  · exact fun ok => ⟨prepared small r big j,ok.2⟩

theorem invocation (small : s.size ≤ 8) (ok : scheduled r s big j w) :
    Trace (invoke (methods r big) (j.request big) (recipe r s big j).script.length)
      (memory s) (.normal (.object owner)) w := by
  rw [Trace,Flow.VM.execution_iff,invoke_iff (models r big),Objects.ArrayRange.invoke_iff]
  exact ⟨_,((scheduled_iff small).mp ok).1,Nat.le_refl _⟩

end JsProof.Test262.ResizeEdit
