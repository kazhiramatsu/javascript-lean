import JSourcePushEffectCriterion

/-! The exact arithmetic criterion lifts to the derived call on every numeric receiver length, including the post-write descriptor. -/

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


open Objects.ArraySearch (truncate toLength)

theorem Push.compatible_call (x : Number) (cfg : Input) (cx : E .t_execution_ctx) :
    let d := Datum.number x
    let t := Push.after d
    let adjusted := Number.ofNat (toLength (truncate x))
    (∃ out, Execution.Derives cfg (.expr (Push.start d) cx
        (F.spec_call_3 (addressOf 5) (WithStmt.boxed 1) F.nil_0) out) ∧
      out.val = normalOut t.val (num adjusted) ∧
      Property.readOwn t.val (Heap.address 1) Objects.Assign.lengthKey =
        some (.data (.primitive (.number adjusted)) true true true)) ↔
      Push.compatible (truncate x) := by
  intro d t adjusted
  let p : E .t_prim := ⟨num x,(Primitive.number x).typed⟩
  have raw : p.val = .val (.primitive d) := rfl
  obtain ⟨frame,written,_,calls⟩ := Push.open_call raw cfg cx
  have exact_size : Push.newSize d = adjusted ↔ Push.compatible (truncate x) :=
    Push.length_iff x
  rw [← exact_size]
  constructor
  · rintro ⟨_,_,_,read⟩
    have same := written.symm.trans read
    unfold Push.stored at same
    exact Datum.number.inj (Objects.Value.primitive.inj (Descriptor.data.inj (Option.some.inj same)).1)
  intro eq
  have emitted : (F.out_ter_2 t (Push.length p)).val = normalOut t.val (num (Push.newSize d)) :=
    PropertyRef.out_eq frame.state.clean (Push.length_value raw)
  rw [← eq]
  exact ⟨_,(calls _).mpr emitted,emitted,written⟩

theorem Push.modern_conversion {x : Number} (ok : Push.compatible (truncate x))
    (cfg : Input) (cx : E .t_execution_ctx) (out : E .t_out) :
    Execution.Derives cfg (.expr (Push.start (.number x)) cx
      (F.spec_call_3 (addressOf 5) (WithStmt.boxed 1) F.nil_0) out) ↔
    out.val = normalOut (Push.after (.number x)).val (num (.ofNat (toLength (truncate x)))) := by
  let p : E .t_prim := ⟨num x,(Primitive.number x).typed⟩
  have raw : p.val = .val (.primitive (.number x)) := rfl
  have exact_size : Push.newSize (.number x) = .ofNat (toLength (truncate x)) :=
    (Push.length_iff x).mpr ok
  rw [← exact_size]
  exact (Push.open_call raw cfg cx).2.2.2 out

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.compatible_call
#print axioms JsProof.JSCert.Source.Push.modern_conversion
