import JSourcePushGetterCall
import JPreservationLocalStatement
import JPreservationSequenceCompose

/-! Package exact property statement results as effects accepted by the statement list semantics. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PushSteps
variable {n j : Nat} {addr : E .t_object_loc} {expr : E .t_ext_expr}
  {integer : E .t_int} {number : E .t_number} {ans : E (.reply .t_int)}
  {req : E (.request .t_int)} {o : Object} {c m : T}

variable {p : E .t_prim} {d : Values.Datum} {en co : Bool} {final : E .t_state}

variable {field : Text}

def Receiver.command (valid : Text.Valid word) (dot : Bool) :=
  F.stat_expr_1 (Receiver.access (HeapReplay.key valid) dot)

/-- A statement proved by the receiver rules can be followed by any
    command that accepts the resulting store and context. -/
theorem Receiver.value_effect (valid : Text.Representable word)
    (state : StateOK st.val) (self : IsObj (getObj st.val (loc i)))
    (last : StateOK post.val) (later : Later st.val post.val)
    (value : Typed.Invariant.Value post.val (.val v))
    (runs : ∀ o, Execution.Derives cfg (.stat st (Receiver.context i strict)
      (Receiver.command valid.1 dot) o) ↔ o.val = normalOut post.val (.val v)) :
    Effect cfg st.val (Receiver.context i strict).val (Receiver.command valid.1 dot).val
      post.val (Concrete.result "normal" (.val v)) := by
  have target := Receiver.target state self (key := HeapReplay.key valid.1)
    rfl valid cfg strict dot
  have source : Typed.Invariant.Source .t_stat (Receiver.command valid.1 dot).val := by
    have eq : (Receiver.command valid.1 dot).val =
        Local.asStatement (Receiver.access (HeapReplay.key valid.1) dot).val :=
      node_eq r918 (single_ok target.source.clean)
    rw [eq]
    exact .node rfl (.group29 .stat_expr_1) r918 (.args target.source .noArgs)
  let actual := F.out_ter_2 post (StringPut.item v)
  have image : actual.val = normalOut post.val (.val v) :=
    PropertyRef.out_eq last.clean (StringPut.value v)
  have exactRun : Switch.Exact cfg st (Receiver.context i strict)
      (Receiver.command valid.1 dot) actual :=
    ⟨(runs actual).mpr image,fun h => Subtype.ext (((runs _).mp h).trans image.symm)⟩
  exact Local.effect state target.context source exactRun last later (.normal (.value value)) image

theorem Push.length_representable : Text.Representable StringBox.name :=
  ⟨StringBox.name_valid,by decide⟩

theorem Push.reread (valid : Text.Valid word) :
    Execution.Derives cfg (.expr (Push.afterGet valid) cx
      (F.spec_object_get_2 (addressOf 65538) (HeapReplay.key StringBox.name_valid)) out) ↔
      out.val = normalOut (Push.afterGet valid).val (num .posZero) := by
  have ready := (Accessor.child_ready valid Push.getter_live).afterPut StringBox.name_valid
    (.fresh Push.zeroValue)
  have hit := Inherited.Layer.ordinary (word := StringBox.name) ready rfl rfl
  rw [Object.own_put] at hit
  exact (Inherited.Path.hit hit).iff StringBox.name_valid rfl (by rw [ready.found]; rfl) .data

theorem Push.read_statement (valid : Text.Valid word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) (out : E .t_out) :
    Execution.Derives cfg (.stat (Push.afterGet valid) (Receiver.context 65538 strict)
      (Receiver.command StringBox.name_valid dot) out) ↔
      out.val = normalOut (Push.afterGet valid).val (num .posZero) := by
  have frame := (Push.getter_frame valid apart cfg (Receiver.context 65538 strict)).1
  have self := frame.later.object 65538 (Receiver.child valid Push.getter_live)
  have target := Receiver.target frame.state self (key := HeapReplay.key StringBox.name_valid)
    rfl Push.length_representable cfg strict dot
  refine (Receiver.lift (e := Receiver.access (HeapReplay.key StringBox.name_valid) dot)
    (l := addressOf 65538) (key := HeapReplay.key StringBox.name_valid)
    target frame.state rfl rfl ?_).trans (Push.reread valid)
  intro o h
  exact Receiver.normal frame.state.clean (StringPut.value Push.zeroValue) ((Push.reread valid).mp h)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.value_effect
#print axioms JsProof.JSCert.Source.Push.length_representable
#print axioms JsProof.JSCert.Source.Push.reread
#print axioms JsProof.JSCert.Source.Push.read_statement
