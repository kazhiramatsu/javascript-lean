import JSourcePushEffectModern

/-! Expose the conversion difference between the ES5 and modern length rules at precisely the same call. -/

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


set_option exponentiation.threshold 4096

def Push.argument (negative : Bool) : E .t_prim :=
  if negative then ⟨num (.ofInt (-1)),(Primitive.number _).typed⟩
  else ⟨Concrete.undef,Primitive.undef.typed⟩

theorem Push.input_value (negative : Bool) :
    (Push.argument negative).val = .val (.primitive (Push.prior negative)) := by
  cases negative <;> rfl

def Push.legacy (negative : Bool) : Values.Number :=
  if negative then .ofNat 4294967295 else .posZero

theorem Push.computed (negative : Bool) :
    Push.newSize (Push.prior negative) = Push.legacy negative := by
  cases negative <;> rfl

theorem Push.common_iff (negative : Bool) :
    Push.newSize (Push.prior negative) = .posZero ↔ negative = false := by
  rw [Push.computed]
  cases negative <;> decide +kernel

theorem Push.program_change (negative : Bool) (cfg : Input) (cx : E .t_execution_ctx) :
    let d := Push.prior negative
    let st := Push.start d
    let t := Push.after d
    Property.Frame st t (WithStmt.pointer 1) StringBox.name ∧
    t ≠ st ∧
    Property.readOwn t.val (Heap.address 1) Objects.Assign.lengthKey =
      some (.data (.primitive (.number (Push.legacy negative))) true true true) ∧
    ∀ out, Execution.Derives cfg (.expr st cx
      (F.spec_call_3 (addressOf 5) (WithStmt.boxed 1) F.nil_0) out) ↔
      out.val = normalOut t.val (num (Push.legacy negative)) := by
  intro d st t
  obtain ⟨frame,changed,same,calls⟩ := Push.open_call (Push.input_value negative) cfg cx
  rw [← Push.computed negative]
  refine ⟨frame,?_,changed,calls⟩
  intro eq
  have no := same.mp eq
  unfold Push.stored at no
  rw [Push.computed] at no
  cases negative <;> cases no

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.input_value
#print axioms JsProof.JSCert.Source.Push.computed
#print axioms JsProof.JSCert.Source.Push.common_iff
#print axioms JsProof.JSCert.Source.Push.program_change
