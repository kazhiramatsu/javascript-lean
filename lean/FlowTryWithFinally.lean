import FlowTryWithTrial
import Test262TryWithFinally

/-!
The explicit member assignment uses ordinary Set on the object.
The inner handler is absent. Normal cleanup retains its pending
throw while changing p1. The outer catch consumes that throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryWithComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Implements Block)
open ThrowAlias (World str field invoke)
open Values (Text)
open TryWith (ctx objectRecord V)
variable {s t : World} {v : V} {x : String}
open TryWith (Trial Payload)
variable {trial : Trial} {pre cleanup : Text}

def setMember (x : Text) : Code World Unit :=
  (Flow.OrdinaryAccess.set (AnnexIteration.fire invoke) 1 (field "p1")
    (str x) (.object 1) 2).bind fun
      | .normal true => .done ()
      | _ => .blocked "failed p1 assignment"

theorem setMember_eq (x : Text) (s : World) :
    store (setMember x) s = TryWith.setMember x s := by
  rw [setMember,store_bind,implementation_eq
    (Flow.OrdinaryAccess.set_iff (AnnexIteration.models invoke) ..),TryWith.setMember]
  apply continue_eq; rintro ⟨status,u⟩
  cases status with
  | normal b => cases b <;> rfl
  | _ => rfl

def raise : Block World V := (retrieve "p3").bind fun v => .done (.thrown v)

theorem raise_eq : Implements raise TryWith.throwP3 := by
  intro s
  rw [raise,sequence,retrieve_eq,TryWith.throwP3]; rfl

def inner (cleanup : Text) :=
  TryFlowComposition.protect .undef raise none (some (put "p1" cleanup))

theorem inner_eq (cleanup : Text) : Implements (inner cleanup) (TryWith.inner cleanup) := by
  intro s
  exact TryFlowComposition.protect_eq (k := none) (c := none)
    (f := some (put "p1" cleanup)) (d := some (TryWith.put "p1" cleanup))
    raise_eq trivial (put_eq _ _) _ _

theorem propagated : Trace (inner cleanup) s (.thrown v) t ↔
    ∃ u, Trace (retrieve "p3") s v u ∧ Trace (write "p1" (str cleanup)) u () t := by
  rw [Trace,trace_iff,inner_eq _ s,TryWith.propagated]
  apply exists_congr; intro u
  rw [Trace,trace_iff,retrieve_eq,Trace,store_trace,write_eq]

def outer (pre cleanup : Text) :=
  (setMember pre).bind fun _ =>
    (TryFlowComposition.protect .undef (inner cleanup)
      (some fun _ => .done (.normal none)) none).bind normal

theorem outer_eq (pre cleanup : Text) (s : World) :
    store (outer pre cleanup) s = TryWith.outer pre cleanup s := by
  rw [outer,store_then,setMember_eq,TryWith.outer]
  apply continue_eq; intro t
  rw [store_bind,TryFlowComposition.protect_eq
    (k := some fun _ => .done (.normal none)) (c := some fun _ => TryFlow.empty)
    (f := none) (d := none) (inner_eq cleanup) (show _ from fun _ _ => rfl) trivial]
  apply continue_eq; rintro ⟨status,u⟩; cases status <;> rfl

theorem outer_iff : Trace (outer pre cleanup) s () t ↔ TryWith.Relayed pre cleanup s t := by
  rw [Trace,store_trace,outer_eq,TryWith.outer_iff]

end JsProof.Test262.TryWithComposition
