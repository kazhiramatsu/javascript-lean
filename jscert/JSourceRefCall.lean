import JSourceRefVia

/-! Stage four is the point where the right operand has been evaluated
    and the original reference has already been captured. Its input
    terms contain the exact object location, key and strictness. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding Value
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262

open JsProof.Test262.BoxedBrand (freshId)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {i : Nat}

variable {word : Text} {st entry : E .t_state} {addr : E .t_object_loc}
  {r : E .t_ref} {a : E .t_resvalue} {v : E .t_value} {key : E .t_string}
  {b : E .t_bool} {e : E .t_ext_expr}

def StringRef.rhs (j : StringWrite) := StringPut.item (.primitive j.value)

theorem StringRef.valid (j : StringWrite) : (StringRef.rhs j).val.ok = true :=
  StringPut.clean _

def StringRef.slot (j : StringWrite) (mode : Bool) :=
  F.resvalue_ref_1 (F.ref_create_value_3 (F.value_object_1 j.ptr)
    j.key (StringDefine.throwing mode))

def StringRef.expr (j : StringWrite) (mode : Bool) :=
  F.expr_assign_4_2 (StringRef.slot j mode) (F.ret_2 j.before (StringRef.rhs j))

theorem StringRef.target (j : StringWrite) (mode : Bool) :
    (StringRef.slot j mode).val = PropertyRef.raw (1+65536) j.word mode :=
  PropertyRef.box (PropertyRef.created
    ((Property.receiver j.heap.layout.ready.pointer).trans j.heap.addressEq)
    rfl (StringDefine.mode_eq mode))

theorem StringRef.clean (j : StringWrite) (mode : Bool) :
    (StringRef.slot j mode).val.ok = true := by
  rw [StringRef.target]
  exact PropertyRef.clean _ _ _

def StringRef.update (j : StringWrite) (cfg : Input) (cx : E .t_execution_ctx)
    (mode enabled : Bool) (g : Judgment) :=
  ∃ written, g = .expr j.before cx (F.spec_object_put_4 j.ptr j.key (StringRef.rhs j)
    (StringDefine.throwing mode)) written ∧ j.Run cfg cx mode enabled written

def StringRef.Run (j : StringWrite) (cfg : Input) (entry : E .t_state)
    (cx : E .t_execution_ctx) (mode enabled : Bool) (out : E .t_out) :=
  ObjectRef.Assign (StringRef.update j cfg cx mode enabled) cfg
    (.expr entry cx (StringRef.expr j mode) out)

def StringRef.Old (j : StringWrite) (cfg : Input) (entry : E .t_state)
    (cx : E .t_execution_ctx) (mode : Bool) (out : E .t_out) :=
  Execution.Derives cfg (.expr entry cx (StringRef.expr j mode) out)

theorem StringRef.put (j : StringWrite) :
    ObjectRef.Via (StringRef.update j cfg cx mode enabled)
      (.expr j.before cx (F.spec_put_value_2 (StringRef.slot j mode) (StringRef.rhs j)) out) ↔
    j.Run cfg cx mode enabled out := by
  rw [ObjectRef.via (addr:=j.ptr) (key:=j.key) (StringRef.target j mode)
    j.heap.addressEq rfl (StringDefine.mode_eq mode) (StringRef.valid j)]
  exact ⟨by rintro ⟨other,eq,run⟩; cases eq; exact run, fun run => ⟨_,rfl,run⟩⟩

theorem StringRef.historical_put (j : StringWrite) :
    Execution.Derives cfg
      (.expr j.before cx (F.spec_put_value_2 (StringRef.slot j mode) (StringRef.rhs j)) out) ↔
    j.Original cfg cx mode out :=
  ObjectRef.put (addr:=j.ptr) (key:=j.key) (StringRef.target j mode)
    j.heap.addressEq rfl (StringDefine.mode_eq mode) (StringRef.valid j)

theorem StringRef.steps (j : StringWrite) :
    StringRef.Run j cfg entry cx mode enabled out ↔
      ∃ written, j.Run cfg cx mode enabled written ∧
        Execution.Derives cfg (.expr j.before cx (F.expr_assign_5_2 (StringRef.rhs j) written) out) := by
  rw [StringRef.Run,StringRef.expr,ObjectRef.assign j.heap.state (StringRef.clean j mode)
    (StringRef.valid j)]
  exact exists_congr fun _ => and_congr_left' (StringRef.put j)

theorem StringRef.historical_steps (j : StringWrite) :
    StringRef.Old j cfg entry cx mode out ↔
      ∃ written, j.Original cfg cx mode written ∧
        Execution.Derives cfg (.expr j.before cx (F.expr_assign_5_2 (StringRef.rhs j) written) out) := by
  rw [StringRef.Old,StringRef.expr,ObjectRef.split j.heap.state (StringRef.clean j mode)
    (StringRef.valid j)]
  exact exists_congr fun _ => and_congr_left' (StringRef.historical_put j)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.valid
#print axioms JsProof.JSCert.Source.StringRef.target
#print axioms JsProof.JSCert.Source.StringRef.clean
#print axioms JsProof.JSCert.Source.StringRef.put
#print axioms JsProof.JSCert.Source.StringRef.historical_put
#print axioms JsProof.JSCert.Source.StringRef.steps
#print axioms JsProof.JSCert.Source.StringRef.historical_steps
