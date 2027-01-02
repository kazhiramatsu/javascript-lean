import FlowTypedCallbackWriteIndexed

/-! Substitute an arbitrary conversion plan at the indexed setter's
coercion boundary. Equivalence of the returned completion alone is
insufficient. The conversion must preserve the exact returned store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedWriteComposition
open TypedArrayWrite
open Flow.Linear (Code effect sequence fetch continue_eq)
open Values (Datum)
variable {S : Type} {hook : Primitive S}

abbrev Input (S : Type) := Objects.Value → Code (TypedArrayWrite.State S) (Objects.Completion Datum)

def Agrees (op : Input S) (hook : Primitive S) : Prop :=
  ∀ v s, effect (op v) s = raw hook s v

def via (op : Input S) (c : Layout) (key : Objects.Key) (v : Objects.Value) :
    Code (TypedArrayWrite.State S) (Objects.Completion Bool) :=
  fetch (TypedArrayUpdate.numeric key) fun n =>
    ((op v).bind fun
      | .normal d => fetch (scalar (isBig c.view.element) d) .done
      | .typeError => .done .typeError
      | .throwValue x => .done (.throwValue x)).bind fun
      | .normal d => (commit c n d).bind fun _ => .done (.normal true)
      | .typeError => .done .typeError
      | .throwValue x => .done (.throwValue x)

theorem via_eq {op : Input S} (ok : Agrees op hook)
    (call : Objects.Calls S) (c : Layout) (key : Objects.Key) (v : Objects.Value)
    (s : TypedArrayWrite.State S) :
    effect (via op c key v) s = setIndexed hook call c s key v (.object c.id) := by
  rw [← indexed_eq hook call,via,indexed,Flow.Linear.lookup,Flow.Linear.lookup]
  apply continue_eq
  intro n
  rw [put,cast,sequence,sequence,sequence,sequence,ok,primitive_eq]
  rfl

end JsProof.Test262.TypedWriteComposition
