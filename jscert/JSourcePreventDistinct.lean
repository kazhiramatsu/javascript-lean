import JSourcePreventFrame

/-! A write through the child passes the holder as the right-hand
    value. Probe both objects in the resulting state to distinguish
    argument identity from receiver identity. -/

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

def Prevent.otherWrite (valid : Text.Valid word) (strict : Bool) :=
  F.spec_object_put_4 (addressOf 65538) (HeapReplay.key valid)
    (F.value_object_1 (addressOf 65537)) (StringDefine.throwing strict)

theorem Prevent.holder_write (valid : Text.Valid word) (strict : Bool) :
    Execution.Derives cfg (.expr (Prevent.start valid) cx (Prevent.otherWrite valid strict) out) ↔
      out = F.out_void_1 (Prevent.after (Prevent.parent valid)) :=
  Prevent.put (Prevent.parent valid) (Accessor.final valid Prevent.live).state
    (Accessor.path valid Prevent.live) (Setter.methods valid Prevent.live) valid rfl
    (StringDefine.clean strict) (Prevent.initial_put valid)

theorem Prevent.holder_probes (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx) :
    let s := Prevent.after (Prevent.parent valid)
    (∀ o, Execution.Derives cfg (.expr s cx (Prevent.observe (addressOf 65537)) o) ↔
      o = F.out_ter_2 s F.false_0) ∧
    (∀ o, Execution.Derives cfg (.expr s cx (Prevent.observe (addressOf 65538)) o) ↔
      o = F.out_ter_2 s F.true_0) := by
  intro s
  have state := (Accessor.final valid Prevent.live).state
  have field : slot (getObj s.val (loc 57)) "object_call_" =
      present (.node "call_prealloc" [loc 57]) := by
    rw [show getObj s.val (loc 57) = _ from
      Prevent.other (Prevent.parent valid) state (k:=loc 57) (by simp [addressOf,loc])]
    exact Prevent.initial_test valid
  have child := Prevent.frame (Prevent.parent valid) state (Prevent.row valid) (by simp [addressOf,loc])
  exact ⟨fun _ => Prevent.observe_iff (Prevent.ready (Prevent.parent valid)) field,
    fun _ => Prevent.observe_iff child field⟩

theorem Prevent.distinct (valid : Text.Valid word) (cfg : Input)
    (cx : E .t_execution_ctx) (strict : Bool) :
    ∃ s : E .t_state, s ≠ Prevent.start valid ∧
      Execution.Derives cfg (.expr (Prevent.start valid) cx (Prevent.otherWrite valid strict)
        (F.out_void_1 s)) ∧
      Execution.Derives cfg (.expr s cx (Prevent.observe (addressOf 65537))
        (F.out_ter_2 s F.false_0)) ∧
      Execution.Derives cfg (.expr s cx (Prevent.observe (addressOf 65538))
        (F.out_ter_2 s F.true_0)) := by
  obtain ⟨holder,child⟩ := Prevent.holder_probes valid cfg cx
  exact ⟨_,Prevent.changed (Prevent.parent valid) rfl,
    (Prevent.holder_write valid strict).mpr rfl,(holder _).mpr rfl,(child _).mpr rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.holder_write
#print axioms JsProof.JSCert.Source.Prevent.holder_probes
#print axioms JsProof.JSCert.Source.Prevent.distinct
