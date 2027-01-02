import JSourcePreventChild

/-! Use assignments as the right-hand operand of further assignments.
    Each outer write consults the heap modified by its inner expression. -/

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

open Typed.Invariant.Script.PreventSteps
variable {o : Object} {c m : T} {n j : Nat} {addr : E .t_object_loc}
  {expr : E .t_ext_expr} {a : E .t_object} {this arg : E .t_value}
  {b : E .t_bool} {argv : E (.seq .t_value)}
variable {g : Option Nat} {en co : Bool} {lhs rhs : E .t_expr}
  {entry middle : E .t_state} {k : Nat}

def Prevent.source (valid : Text.Representable word) (dot : Bool) (rest : List Bool) :=
  Setter.chain valid (dot :: rest) F.expr_this_0

theorem Prevent.first_write (valid : Text.Representable word) (cfg : Input)
    (strict dot : Bool) :
    Local.Evaluation cfg (Prevent.start valid.1) (Receiver.context 65538 strict)
      (Prevent.source valid dot []).val (Prevent.finish valid.1)
      (F.value_object_1 (addressOf 65538)).val := by
  have state := (Accessor.final valid.1 Prevent.live).state
  have obj := Receiver.child valid.1 Prevent.live
  have target := Receiver.target state obj (key:=HeapReplay.key valid.1) rfl valid cfg strict dot
  exact Prevent.assignment target (Prevent.self_arg state obj cfg strict)
    (Prevent.row valid.1) (Accessor.path valid.1 Prevent.live) (Setter.methods valid.1 _)
    rfl valid.1 (key:=HeapReplay.key valid.1) rfl (Prevent.initial_put valid.1)

theorem Prevent.chain (valid : Text.Representable word) (cfg : Input)
    (strict dot : Bool) (rest : List Bool) :
    Local.Evaluation cfg (Prevent.start valid.1) (Receiver.context 65538 strict)
      (Prevent.source valid dot rest).val (Prevent.finish valid.1)
      (F.value_object_1 (addressOf 65538)).val := by
  induction rest generalizing dot with
  | nil => exact Prevent.first_write valid cfg strict dot
  | cons inner rest ih =>
    have state := (Accessor.final valid.1 Prevent.live).state
    have target := Receiver.target state (Receiver.child valid.1 Prevent.live)
      (key:=HeapReplay.key valid.1) rfl valid cfg strict dot
    exact Setter.evaluation (rhs:=Prevent.source valid inner rest)
      (l:=addressOf 65538) (key:=HeapReplay.key valid.1) target (ih inner) rfl rfl
      (fun _ => Prevent.repeat_put valid.1 strict)
      (Prevent.end_state valid.1).1 (.refl _)

theorem Prevent.statement (valid : Text.Representable word) (cfg : Input)
    (strict dot : Bool) (rest : List Bool) :
    Effect cfg (Prevent.start valid.1).val (Receiver.context 65538 strict).val
      (Local.asStatement (Prevent.source valid dot rest).val) (Prevent.finish valid.1).val
      (Concrete.result "normal" (loc 65538)) := by
  have image : (F.value_object_1 (addressOf 65538)).val = loc 65538 :=
    Property.receiver (Prevent.row valid.1).pointer
  exact image ▸ (Prevent.chain valid cfg strict dot rest).statement

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.first_write
#print axioms JsProof.JSCert.Source.Prevent.chain
#print axioms JsProof.JSCert.Source.Prevent.statement
