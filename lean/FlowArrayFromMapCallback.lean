import FlowArrayFromMapPath
import FlowCallbackReceiver
import FlowTypedSequencePush

/-! Bind this with the selected script mode before inspecting the
arguments. Push the report object before evaluating the product. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMapComposition
open Flow.Linear (Code effect machine fetch require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open IteratorMap
open GeneratorMeta (V)
variable {p : IteratorMap.Program} {m : Bool} {b : Body} {h t : Memory} {xs : List Check}
  {i : ObjectId} {v w : V}

open TypedSequencePlans (push push_store)
open Objects.ArrayCallback (argumentRecord)
open Compound.ArithmeticNumber (product)
open Values (Number)

def report (v : V) : Code Memory V :=
  (push Id.log [v]).bind fun _ => .done .undef

theorem report_effect (h : Memory) (v : V) : effect (report v) h = log h v := by
  rw [report,Flow.Linear.resume,push_store,log]
  rfl

def scale (self x k : V) (factor : Number) : Code Memory V :=
  .read fun h =>
    let (i,t) := h.allocate (argumentRecord Id.root [x,k])
    .write t <| .read fun mid =>
      let (j,u) := mid.allocate (recorded i self)
      .write u <| (push Id.log [.object j]).bind fun _ =>
        match x with
        | .primitive (.number n) => fetch (product n factor) fun p => .done (.primitive (.number p))
        | _ => .blocked "unsupported mapper input"

theorem scale_effect (h : Memory) (self x k : V) (factor : Number) :
    effect (scale self x k factor) h = scaled h self x k factor := by
  unfold scale scaled
  dsimp only [effect]
  rw [Flow.Linear.resume,push_store]
  apply Flow.Linear.continue_eq
  intro t
  cases x with
  | primitive d =>
    cases d with
    | number n => exact Flow.Linear.lookup_eq (fun _ => rfl)
    | _ => rfl
  | _ => rfl

def body (b : Body) (self x k : V) : Code Memory V :=
  match b with
  | .args => .read fun h =>
    let (i,t) := h.allocate (argumentRecord Id.root [x,k])
    .write t (report (.object i))
  | .receiver _ => report self
  | .values => .read fun h =>
    .write {h with extra := {h.extra with value := h.extra.later,later := .primitive .null}}
      (.done h.extra.value)
  | .list _ factor _ => scale self x k factor
  | _ => .blocked "no mapper"

theorem body_effect (b : Body) (h : Memory) (self x k : V) :
    effect (body b self x k) h = execute b h self x k := by
  cases b with
  | args => exact report_effect _ _
  | receiver => exact report_effect _ _
  | list => exact scale_effect _ _ _ _ _
  | _ => rfl

def apply (m : Bool) (b : Body) (self x k : V) :=
  (Flow.CallbackReceiver.bind noBoxes Id.global m self).bind fun actual => body b actual x k

theorem apply_effect (m : Bool) (b : Body) (self x k : V) (h : Memory) :
    effect (apply m b self x k) h = callback m b h self [x,k] := by
  rw [apply,sequence,Flow.CallbackReceiver.bind_eq,callback,IteratorMap.bind]
  apply Flow.Linear.continue_eq
  rintro ⟨actual,t⟩
  exact body_effect b t actual x k

end JsProof.Test262.IteratorMapComposition
