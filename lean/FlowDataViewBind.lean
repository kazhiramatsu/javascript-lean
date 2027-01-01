import FlowDataViewAllocate
import FlowDataViewOrder

/-!
Initializers evaluate only after the declaration or reassignment
precondition. A poisoned argument object and its callable occupy two
fresh positions, and registering the hook is separate from calling it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewFlow
open Objects Objects.DataViews Flow.Linear
open Flow
open TypedArrayBrands (Store Buffer Allocation V)
open DataViewRange (State Arg Init Hook)
variable {h k : State}
variable {S A B C E : Type} {s t u : S}


def register (method : Hook) : Code State V :=
  .read fun h =>
    (heap.lift id (allocate .plain)).bind fun value =>
    (heap.lift id (allocate .function)).bind fun _ =>
    .read fun current =>
      .write {current with hooks := (h.heap.next,method)::current.hooks} (.done value)

def init : Init → Code State V
  | .empty => .done .undef
  | .value arg => .read fun h => fetch (arg.eval h) .done
  | .buffer size => heap.lift id (buffer (.fresh size))
  | .view source offset size => view false source offset size
  | .bytes source offset size => view true source offset size
  | .symbol => .read fun h =>
      .write {h with heap := h.heap.symbol.2} (.done h.heap.symbol.1)
  | .poisoned method => register method

theorem init_eq (h : State) (expr : Init) : effect (init expr) h = expr.eval h := by
  cases expr with
  | view source offset size => exact view_eq h false source offset size
  | bytes source offset size => exact view_eq h true source offset size
  | value arg =>
    rw [init,effect,Linear.lookup,Init.eval]
    cases arg.eval h <;> rfl
  | _ => rfl

def bindVar (name : String) (expr : Init) (declare : Bool) : Code State Unit :=
  .read fun h => Linear.require ((h.heap.lookup name).isNone = declare)
    ((init expr).bind fun x => heap.lift id (assignName name x))

theorem bind_eq (name : String) (expr : Init) (declare : Bool) (h : State) :
    Linear.store (bindVar name expr declare) h = h.bind name expr declare := by
  rw [bindVar,store_read,store_require,State.bind]
  apply continue_eq
  intro
  rw [store_bind,init_eq]
  apply continue_eq
  rintro ⟨v,t⟩
  rfl

theorem bind_iff {name : String} {expr : Init} {declare : Bool} :
    Trace (bindVar name expr declare) h () k ↔ h.bind name expr declare = some k := by
  rw [Trace,store_trace,bind_eq]

end JsProof.Test262.DataViewFlow
