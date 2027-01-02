import JSourceImmutableProgram
import JSourceGetterDenied
import JSourceDefineOrdinary
import JPreservationPropertyFrame

/-! Track the arguments object, its allocation and its extensibility through each definition. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)


open WithStmt (pointer boxed_value pointer_clean)

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

open Objects (Descriptor Object)
open Script.Global (text_clean atom_clean)
variable {o : Object} {desc : Descriptor} {word : Values.Text}
  {ptr : E .t_object_loc} {fail : E .t_bool} {fields : E .t_descriptor}
  {scope : E (.seq .t_env_loc)} {vs : List Flow.Val} {s t : T}

def ArgObject.tag := units [65,114,103,117,109,101,110,116,115]
def ArgObject.addr (n : Nat) := Typed.Total.Heap.address n

structure ArgObject.Layout (st : E .t_state) (n : Nat) (o : Object) : Prop where
  state : StateOK st.val
  heap : HeapReplay.Ready st (pointer n) o ArgObject.tag nilV
  extensible : o.extensible = true
  thrower : LiveAccessor st.val (some 73)

theorem ArgObject.Layout.live (h : ArgObject.Layout st n o) :
    Typed.Invariant.Value st.val (ArgObject.addr n) := by
  refine .object ?_
  change IsObj (getObj st.val (pointer n).val)
  rw [h.heap.found]
  exact ⟨o,ArgObject.tag,nilV,rfl,text_clean _,Catch.nil_ok⟩

theorem ArgObject.Layout.vacant (h : ArgObject.Layout st n o)
    (missing : o.own (.string word) = none) :
    Script.Global.Vacant st.val (pointer n).val word := by
  refine ⟨⟨pointer_clean _,⟨o,?_,missing⟩,?_⟩,?_⟩ <;> rw [h.heap.found] <;> rfl

theorem ArgObject.Layout.stored (h : ArgObject.Layout st n o) (valid : Values.Text.Valid word)
    (safe : LiveDescriptor st.val desc) :
    ArgObject.Layout (h.heap.put valid desc) n (o.put (.string word) desc) ∧
    Immutable.Keeps st (h.heap.put valid desc) := by
  have frame := Property.Frame.descriptor h.heap valid h.state safe
  exact ⟨⟨frame.state,h.heap.afterPut valid desc,h.extensible,frame.later.accessor _ h.thrower⟩,
    frame.state,frame.later,frame.env⟩

theorem Immutable.Keeps.trans (a : Immutable.Keeps st mid) (b : Immutable.Keeps mid post) :
    Immutable.Keeps st post :=
  ⟨b.sound,a.later.trans b.later,b.environments.trans a.environments⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Layout.live
#print axioms JsProof.JSCert.Source.ArgObject.Layout.vacant
#print axioms JsProof.JSCert.Source.ArgObject.Layout.stored
#print axioms JsProof.JSCert.Source.Immutable.Keeps.trans
