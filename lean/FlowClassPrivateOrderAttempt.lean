import FlowClassPrivateOrderStamp
import FlowClassPrivateOrderSingle
import Test262ClassPrivateOrderResult

/-! Every supported assignment alternative exits with the exact heap
    used by the following observation, including the abrupt alternatives. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}

def attempt : Subject → Option Address → Classes.StampFlow.Task (Objects.Completion V)
  | .early,none => Classes.StampFlow.body (viaGetter none)
  | .poison,some a => Classes.StampFlow.body (viaGetter (some a))
  | .stamp v,some a => stamp a v
  | .single mode n,some a => Classes.StampFlow.body (single mode n a)
  | .rest list,some a => Classes.StampFlow.body (rest list a)
  | _,_ => .blocked "assignment target and receiver disagree"

theorem body_exit {α : Type} {op : ProgramStep α} {w out} {P : World → Prop}
    (step : ∀ {u}, Runs machine op h out u ↔ P u) :
    Runs Classes.StampFlow.machine (Classes.StampFlow.body op) (frame h) out w ↔
      ∃ u, P u ∧ frame u = w := by
  rw [Classes.StampFlow.body_iff]
  constructor
  · rintro ⟨_,ran,rfl⟩
    exact ⟨_,step.mp ran,rfl⟩
  · rintro ⟨_,ok,rfl⟩
    exact ⟨_,step.mpr ok,rfl⟩

theorem attempt_iff {out w target} (entered : Enter s target h) :
    Runs Classes.StampFlow.machine (attempt s target) (frame h) out w ↔
      ∃ u, Attempt h s target (out,u) ∧ frame u = w := by
  cases s <;> cases target <;> dsimp only [attempt]
  all_goals first
    | exact ⟨fun bad => (by nomatch bad),fun ⟨_,bad,_⟩ => False.elim bad⟩
    | exact body_exit early_iff
    | exact body_exit poison_iff
    | exact stamp_iff entered
    | exact body_exit single_iff
    | exact body_exit (rest_iff entered.missing)

end JsProof.Test262.ClassPrivateOrder.OrderFlow
