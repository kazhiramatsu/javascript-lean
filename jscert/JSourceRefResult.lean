import JSourceRefCall

/-! Determine both the value and the store of an assignment expression.
    An ignored sloppy assignment and a successful one both return the
    right operand. Their resulting heaps remain distinguishable. -/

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

def StringRef.exit (j : StringWrite) (mode enabled : Bool) :=
  if enabled || !mode then F.out_ter_2 (j.after enabled) (StringRef.rhs j)
  else j.reply mode enabled

theorem StringRef.normal_value (j : StringWrite) (ok : enabled = true ∨ mode = false) :
    (StringRef.exit j mode enabled).val =
      normalOut (j.after enabled).val (.val (.primitive j.value)) := by
  have yes : (enabled || !mode) = true := by
    rcases ok with rfl | rfl <;> simp
  rw [StringRef.exit,ite_eq_left yes]
  exact DataGet.normal (j.layout enabled).state.clean (.primitive j.value) true true true

theorem StringRef.error_value (j : StringWrite) :
    (StringRef.exit j true false).val =
      done (TypeErrorBox.outHeap j.before 2) (result "throw" (Total.Heap.address 2)) :=
  StringReject.strict j.heap

theorem StringRef.finish (j : StringWrite) :
    Execution.Derives cfg (.expr j.before cx
      (F.expr_assign_5_2 (StringRef.rhs j) (j.reply mode enabled)) out) ↔
      out = StringRef.exit j mode enabled := by
  by_cases ok : enabled = true ∨ mode = false
  · have yes : (enabled || !mode) = true := by
      rcases ok with rfl | rfl <;> simp
    rw [StringRef.exit,ite_eq_left yes]
    exact ObjectRef.complete (j.layout enabled).state (StringRef.valid j)
      (j.normal_iff.mpr ⟨ok,rfl⟩)
  · obtain ⟨rfl,rfl⟩ : enabled = false ∧ mode = true := by
      cases enabled <;> cases mode <;> simp_all
    have hit := StringReject.next_slot j.heap
    exact ObjectRef.abrupt (written := j.reply true false) (StringRef.valid j) (TypeErrorBox.written j.heap.state hit).1
      (.raised (TypeErrorBox.live j.heap.state hit))
      (by change ("restype_throw" : String) ≠ "restype_normal"; decide)
      (StringReject.strict j.heap)

theorem StringRef.run_iff (j : StringWrite) :
    StringRef.Run j cfg entry cx mode enabled out ↔
      enabled = j.current.isNone ∧ out = StringRef.exit j mode enabled := by
  rw [StringRef.steps]
  constructor
  · rintro ⟨written,run,tail⟩
    obtain ⟨eq,rfl⟩ := j.run_iff.mp run
    exact ⟨eq,(StringRef.finish j).mp tail⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,j.total cfg cx mode,(StringRef.finish j).mpr rfl⟩

theorem StringRef.historical (j : StringWrite) :
    StringRef.Old j cfg entry cx mode out ↔
      ∃ d, j.prior = some d ∧ out = StringRef.exit j mode d.isNone := by
  rw [StringRef.historical_steps]
  constructor
  · rintro ⟨written,run,tail⟩
    obtain ⟨d,eq,rfl⟩ := j.original_iff.mp run
    exact ⟨d,eq,(StringRef.finish j).mp tail⟩
  · rintro ⟨d,seen,rfl⟩
    exact ⟨_,(j.previous seen).mpr rfl,(StringRef.finish j).mpr rfl⟩

theorem StringRef.total (j : StringWrite) (cfg : Input) (entry : E .t_state)
    (cx : E .t_execution_ctx) (mode : Bool) :
    StringRef.Run j cfg entry cx mode j.current.isNone (StringRef.exit j mode j.current.isNone) :=
  (StringRef.run_iff j).mpr ⟨rfl,rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.normal_value
#print axioms JsProof.JSCert.Source.StringRef.error_value
#print axioms JsProof.JSCert.Source.StringRef.finish
#print axioms JsProof.JSCert.Source.StringRef.run_iff
#print axioms JsProof.JSCert.Source.StringRef.historical
#print axioms JsProof.JSCert.Source.StringRef.total
