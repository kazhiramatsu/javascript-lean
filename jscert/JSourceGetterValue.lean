import JSourceGetterWitness
import JPreservationWithConvert

/-! Object.prototype.valueOf returns the receiver object unchanged.
    Identify the preallocated function in the initial JSCert heap,
    select its rule and invert the ToObject child. -/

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

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}


def Accessor.baseFn :=
  Concrete.builtin (pre "prealloc_function_proto") (text "Function") [("length",num (.ofNat 0),false)]

theorem Accessor.value_layout :
    getObj initial (loc 66) = nativeFn (loc 66) false Accessor.baseFn := by rfl

theorem Accessor.initial_value :
    slot (getObj initial (loc 66)) "object_call_" = present (.node "call_prealloc" [loc 66]) := by
  have keyed : Keyed Accessor.baseFn := keyed_builtin _ _ _ (by decide +kernel)
  rw [Accessor.value_layout]
  exact (keyed.native_call _ _).2

theorem Accessor.value_identity : F.prealloc_object_proto_value_of_0.val = loc 66 :=
  (WithStmt.preset r426).trans rfl

theorem Accessor.value_of_args
    {argv : E (.seq .t_value)} (args_ok : argv.val.ok = true) {n : Nat} :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_prealloc_3 F.prealloc_object_proto_value_of_0
        (WithStmt.boxed n) argv) out) ↔
      out = F.out_ter_2 st (WithStmt.pointer n) := by
  constructor
  · intro ran
    have clean : (WithStmt.boxed n).val.ok = true := by
      rw [WithStmt.boxed_value]
      exact WithStmt.pointer_clean _
    have code := Accessor.raw_builtin_args args_ok Accessor.value_identity clean
    generalize F.spec_call_prealloc_3 F.prealloc_object_proto_value_of_0
      (WithStmt.boxed n) argv = expr at ran code
    have selected : Preallocated.Call cfg .prealloc_object_proto_value_of (.expr st cx expr out) :=
      Preallocated.select ran code
    cases selected with
    | red_spec_call_object_proto_value_of _ _ this args _ body =>
      have input : this.val = (WithStmt.boxed n).val := (triple (unwrap r655 code).2).2.1
      refine WithStmt.convert_only body ?_
      change op {} "spec_to_object" [this.val] = _
      rw [input,WithStmt.boxed_value]
      exact node_eq r894 (single_ok (WithStmt.pointer_clean _))
  · rintro rfl
    exact .red_spec_call_object_proto_value_of _ _ _ _ _ (.red_spec_to_object_object _ _ _)

theorem Accessor.value_of {n : Nat} :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_prealloc_3 F.prealloc_object_proto_value_of_0
        (WithStmt.boxed n) F.nil_0) out) ↔
      out = F.out_ter_2 st (WithStmt.pointer n) :=
  Accessor.value_of_args (argv:=F.nil_0) Accessor.empty_clean

theorem Accessor.value_both (n : Nat) :
    DataGet.Both cfg (.expr st cx
      (F.spec_call_prealloc_3 F.prealloc_object_proto_value_of_0 (WithStmt.boxed n) F.nil_0)
      (F.out_ter_2 st (WithStmt.pointer n))) :=
  ⟨.red_spec_call_object_proto_value_of _ _ _ _ _ (.red_spec_to_object_object _ _ _),
    Accessor.value_of.mpr rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.value_layout
#print axioms JsProof.JSCert.Source.Accessor.initial_value
#print axioms JsProof.JSCert.Source.Accessor.value_identity
#print axioms JsProof.JSCert.Source.Accessor.value_of_args
#print axioms JsProof.JSCert.Source.Accessor.value_of
#print axioms JsProof.JSCert.Source.Accessor.value_both
