import JSourcePushRepeatStatement
import JSourceForSpinDeterministic

/-! The first loop turn changes the child. Every later turn reads and rewrites that same length. -/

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

def Push.savedZero : Switch.Saved :=
  ⟨num .posZero,(Normal.value (.primitive (.number .posZero))).typed initial_typed_state⟩

def Push.loopState (valid : Text.Valid word) : Nat → E .t_state
  | 0 => Push.beforeGet valid
  | _+1 => Push.afterGet valid

def Push.loopValue : Nat → Switch.Saved
  | 0 => F.resvalue_empty_0
  | _+1 => Push.savedZero

theorem Push.zero_clean : Push.savedZero.val.ok = true :=
  (Normal.value (.primitive (.number .posZero))).clean initial_typed_state

theorem Push.loop_trace (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) :
    Spin.Trace cfg (Receiver.context 65538 strict) ForLoop.Reference.labels
      F.None_0 F.None_0 (Receiver.command valid.1 dot) (Push.loopState valid.1) Push.loopValue := by
  intro n
  cases n with
  | zero =>
    exact Spin.effect (labs:=ForLoop.Reference.labels) Loop.plain_source.clean
      Spin.empty_clean Push.zero_clean .omitted
      (Push.getter_prefix valid apart cfg strict dot) rfl (.inl rfl) .omitted
  | succ k =>
    exact Spin.effect (labs:=ForLoop.Reference.labels) Loop.plain_source.clean
      Push.zero_clean Push.zero_clean .omitted
      (Push.repeated_effect valid apart cfg strict dot) rfl (.inl rfl) .omitted

def Push.loop (valid : Text.Valid word) (dot : Bool) :=
  F.stat_for_5 ForLoop.Reference.labels F.None_0 F.None_0 F.None_0 (Receiver.command valid dot)

theorem Push.loop_source (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (dot : Bool) : Typed.Invariant.Source .t_stat (Push.loop valid.1 dot).val := by
  have none : Typed.Invariant.Source (.opt .t_expr) (@F.None_0 .t_expr).val := ForLoop.no_init.symm ▸ .none
  exact Spin.loop_source (labs:=ForLoop.Reference.labels) (p:=Receiver.command valid.1 dot)
    Loop.plain_source none none (Push.getter_prefix valid apart {} false dot).source

theorem Push.loop_infinite (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) :
    Spin.Infinite cfg (Receiver.context 65538 strict) ForLoop.Reference.labels F.None_0 F.None_0
      (Receiver.command valid.1 dot) (Push.beforeGet valid.1) F.resvalue_empty_0 :=
  ⟨_,_,rfl,rfl,Push.loop_trace valid apart cfg strict dot⟩

theorem Push.loop_never (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) (out : E .t_out) :
    ¬Execution.Derives cfg (.stat (Push.beforeGet valid.1) (Receiver.context 65538 strict)
      (Push.loop valid.1 dot) out) :=
  (Push.loop_infinite valid apart cfg strict dot).no_statement out

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.zero_clean
#print axioms JsProof.JSCert.Source.Push.loop_trace
#print axioms JsProof.JSCert.Source.Push.loop_source
#print axioms JsProof.JSCert.Source.Push.loop_infinite
#print axioms JsProof.JSCert.Source.Push.loop_never
