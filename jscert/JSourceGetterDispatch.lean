import JSourceGetterFields

/-! The Get continuation takes no arguments into a getter. Its 'this'
    comes from the original receiver even when the descriptor was inherited.
    There is no normalization of a thrown, divergent or effectful outcome. -/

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


def Accessor.noneOut (st : E .t_state) :=
  F.out_ter_2 st (F.res_normal_1 (F.resvalue_value_1 (F.value_prim_1 F.undef_0)))

def Accessor.Next (judge : Judgment → Prop) (st : E .t_state) (cx : E .t_execution_ctx)
    (receiver : E .t_value) (g : Option Nat) (out : E .t_out) : Prop :=
  match g with
  | none => out = Accessor.noneOut st
  | some id => judge (.expr st cx (F.spec_call_3 (Binder.address id) receiver F.nil_0) out)

theorem Accessor.select (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get_3" [receiver.val,acc g]) :
    Accessor.Next (Execution.Derives cfg) st cx receiver g out := by
  cases Script.GetterSteps.at_spec_object_get_3 run code (quiet rfl) with
  | red_spec_object_get_3_accessor_undef _ _ this =>
    have read : (F.value_prim_1 F.undef_0).val = acc g := (pair_args (unwrap r831 code).2).2
    rw [Accessor.undefined] at read
    cases g with
    | none => rfl
    | some => cases read
  | red_spec_object_get_3_accessor_object _ _ this getter _ child =>
    obtain ⟨same,raw⟩ := pair_args (unwrap r831 code).2
    have yes : this = receiver := Subtype.ext same
    have hit : (F.value_object_1 getter).val = acc g := raw
    obtain ⟨id,rfl,eq⟩ := Accessor.pointer getter (by rw [hit]; exact Accessor.option_clean g)
    rw [eq] at hit
    cases g with
    | none => cases hit
    | some j =>
      have name : id = j := Objects.Value.object.inj (T.val.inj hit)
      subst j
      subst this
      exact child

theorem Accessor.projection (g setter : Option Nat) (e f : Bool) :
    F.attributes_accessor_get_1 (Field.access g setter e f) =
      match g with
      | none => F.value_prim_1 F.undef_0
      | some i => F.value_object_1 (Binder.address i) := by
  apply Subtype.ext
  rw [Accessor.getter]
  cases g with
  | none => exact Accessor.undefined.symm
  | some i => exact (Binder.location_image (raw:=Binder.address i) (i:=i) rfl).symm

theorem Accessor.produce
    (child : Accessor.Next (DataGet.Both cfg) st cx receiver g out) :
    DataGet.Both cfg (.expr st cx (F.spec_object_get_3_2 receiver
      (F.attributes_accessor_get_1 (Field.access g setter e f))) out) := by
  rw [Accessor.projection]
  cases g with
  | none =>
    have final : out = Accessor.noneOut st := child
    subst out
    exact ⟨.red_spec_object_get_3_accessor_undef st cx receiver,
      .red_spec_object_get_3_accessor_undef st cx receiver⟩
  | some i =>
    have actual : DataGet.Both cfg
        (.expr st cx (F.spec_call_3 (Binder.address i) receiver F.nil_0) out) := child
    exact ⟨.red_spec_object_get_3_accessor_object st cx receiver _ out actual.reference,
      .red_spec_object_get_3_accessor_object st cx receiver _ out actual.execution⟩

theorem Accessor.execution
    (child : Accessor.Next (Execution.Derives cfg) st cx receiver g out) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_3_2 receiver
      (F.attributes_accessor_get_1 (Field.access g setter e f))) out) := by
  rw [Accessor.projection]
  cases g with
  | none =>
    have final : out = Accessor.noneOut st := child
    subst out
    exact .red_spec_object_get_3_accessor_undef st cx receiver
  | some i =>
    exact .red_spec_object_get_3_accessor_object st cx receiver (Binder.address i) out child

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.select
#print axioms JsProof.JSCert.Source.Accessor.projection
#print axioms JsProof.JSCert.Source.Accessor.produce
#print axioms JsProof.JSCert.Source.Accessor.execution
