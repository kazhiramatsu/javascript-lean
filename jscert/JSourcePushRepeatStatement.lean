import JSourcePushRepeatCall

/-! Repeated evaluations retain the full store and normal positive zero completion. -/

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

open Typed.Invariant.Script
open Typed.Invariant.Script.PushSteps
open Switch (Exact)

theorem Push.repeated_statement (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) (out : E .t_out) :
    Execution.Derives cfg (.stat (Push.afterGet valid.1) (Receiver.context 65538 strict)
      (Receiver.command valid.1 dot) out) ↔
      out.val = normalOut (Push.afterGet valid.1).val (num .posZero) := by
  have frame := (Push.getter_frame valid.1 apart cfg (Receiver.context 65538 strict)).1
  have self := frame.later.object 65538 (Receiver.child valid.1 Push.getter_live)
  have target := Receiver.target frame.state self (key:=HeapReplay.key valid.1)
    rfl valid cfg strict dot
  refine (Receiver.lift (e:=Receiver.access (HeapReplay.key valid.1) dot)
    (l:=addressOf 65538) (key:=HeapReplay.key valid.1) target frame.state rfl rfl ?_).trans
      (Push.repeated_read valid.1 apart)
  intro o h
  exact Receiver.normal frame.state.clean (StringPut.value Push.zeroValue)
    ((Push.repeated_read valid.1 apart).mp h)

theorem Push.repeated_effect (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) :
    Effect cfg (Push.afterGet valid.1).val (Receiver.context 65538 strict).val
      (Receiver.command valid.1 dot).val (Push.afterGet valid.1).val
      (Concrete.result "normal" (num .posZero)) := by
  have frame := (Push.getter_frame valid.1 apart cfg (Receiver.context 65538 strict)).1
  have self := frame.later.object 65538 (Receiver.child valid.1 Push.getter_live)
  exact Receiver.value_effect valid frame.state self frame.state (.refl _)
    (v:=Push.zeroValue) (.primitive (.number _))
    (Push.repeated_statement valid apart cfg strict dot)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.repeated_statement
#print axioms JsProof.JSCert.Source.Push.repeated_effect
