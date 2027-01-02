import JSourceGetterFields
import JSourceAddRun

/-! A property's setter controls writability. An absent getter or a
    non-extensible receiver does not prevent invoking an inherited setter. -/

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

open Typed.Invariant.Script.AddSteps
variable {g setter parent : Option Nat} {en co : Bool}
  {expr : E .t_ext_expr} {b : E .t_bool} {n : Nat} {d : Option Descriptor}
  {k : E .t_string} {p : Getter}

theorem Setter.field (g setter : Option Nat) (en co : Bool) :
    (F.attributes_accessor_set_1 (Field.access g setter en co)).val = acc setter := by
  change op {} "attributes_accessor_set" [.attr (.accessor g setter en co)] = _
  exact compute_eq r92 (single_ok (by simp [T.ok])) rfl

theorem Setter.unset (g : Option Nat) (en co : Bool) :
    F.attributes_accessor_set_1 (Field.access g none en co) = F.value_prim_1 F.undef_0 :=
  Subtype.ext ((Setter.field g none en co).trans Accessor.undefined.symm)

theorem Setter.present (g : Option Nat) (i : Nat) (en co : Bool) :
    F.attributes_accessor_set_1 (Field.access g (some i) en co) =
      F.value_object_1 (addressOf i) :=
  Subtype.ext ((Setter.field g (some i) en co).trans
    (Property.receiver (addr:=addressOf i) (by simp [addressOf,loc,T.ok])).symm)

theorem Setter.distinct (i : Nat) :
    F.value_object_1 (addressOf i) ≠ F.value_prim_1 F.undef_0 := by
  intro eq
  have same := congrArg Subtype.val eq
  rw [Property.receiver (by simp [addressOf,loc,T.ok]),Accessor.undefined] at same
  cases same

theorem Setter.permission (g setter : Option Nat) (en co : Bool) :
    choose (F.attributes_accessor_set_1 (Field.access g setter en co) =
      F.value_prim_1 F.undef_0) F.false_0 F.true_0 = StringDefine.throwing setter.isSome := by
  cases setter with
  | none => simp [choose,Setter.unset,StringDefine.throwing]
  | some n => simp [choose,Setter.present,Setter.distinct,StringDefine.throwing]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.field
#print axioms JsProof.JSCert.Source.Setter.unset
#print axioms JsProof.JSCert.Source.Setter.present
#print axioms JsProof.JSCert.Source.Setter.distinct
#print axioms JsProof.JSCert.Source.Setter.permission
