import JSourcePreventMeasurements

/-! The complete nonempty chain and the distinct-argument write
    have the same visible changes in both models. The post-state changes
    are required even if the enclosing context discards the result. -/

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

theorem Prevent.agreement (valid : Text.Representable word) (cfg : Input)
    (strict dot : Bool) (rest : List Bool) (reply : T) :
    let s := Prevent.start valid.1
    let cx := Receiver.context 65538 strict
    let after := Prevent.finish valid.1
    Runs cfg s.val cx.val (Local.asStatement (Prevent.source valid dot rest).val) reply ↔
      ∃ h, Prevent.sequence word strict (dot :: rest) = some (.normal (.object 2),h) ∧
        h.extra = List.replicate (rest.length + 1) (Prevent.event 2) ∧
        reply = done after.val (Concrete.result "normal" (loc 65538)) ∧
        after ≠ s ∧ Prevent.Matches cfg cx after h := by
  intro s cx after
  rw [(Prevent.statement valid cfg strict dot rest).execution_iff]
  constructor
  · intro eq
    exact ⟨_,Prevent.observation word strict (dot :: rest),rfl,eq,
      Prevent.changed (Prevent.row valid.1) rfl,Prevent.child_matches valid.1 cfg cx _⟩
  · rintro ⟨_,_,_,eq,_⟩
    exact eq

theorem Prevent.holder_agreement (valid : Text.Valid word) (cfg : Input)
    (cx : E .t_execution_ctx) (strict : Bool) (out : E .t_out) :
    let start := Prevent.start valid
    let after := Prevent.after (Prevent.parent valid)
    Execution.Derives cfg (.expr start cx (Prevent.otherWrite valid strict) out) ↔
      ∃ h, Objects.set Prevent.run (Prevent.graph word true true []) 2 (.string word)
        (.object 1) (.object 2) 2 = some (.normal true,h) ∧
        h.extra = [Prevent.event 1] ∧ out = F.out_void_1 after ∧
        after ≠ start ∧ Prevent.Matches cfg cx after h := by
  intro start after
  rw [Prevent.holder_write valid strict]
  constructor
  · intro eq
    obtain ⟨holder,child⟩ := Prevent.holder_probes valid cfg cx
    have ok := (Prevent.state (Prevent.parent valid) (Accessor.final valid Prevent.live).state).1
    exact ⟨_,Prevent.edit_holder word true true [],rfl,eq,
      Prevent.changed (Prevent.parent valid) rfl,Prevent.matches ok holder child⟩
  · rintro ⟨_,_,_,eq,_⟩
    exact eq

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.agreement
#print axioms JsProof.JSCert.Source.Prevent.holder_agreement
