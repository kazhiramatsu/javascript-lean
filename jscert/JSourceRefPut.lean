import JSourceWriteSource
import JPreservationLocalAssignment
import JSiteDataRef

/-! PutValue for an actual object reference preserves the original
    key, strictness and every outcome of [[Put]]. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects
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

inductive ObjectRef.Via (put : Judgment → Prop) : Judgment → Prop where
  | property {st : E .t_state} {cx : E .t_execution_ctx} {l : E .t_object_loc} {r : E .t_ref} {v : E .t_value} {out : E .t_out}
      (object : holds (F.ref_is_property_1 r))
      (base : F.ref_base_1 r = F.ref_base_type_value_1 l)
      (ordinary : ¬ holds (F.ref_has_primitive_base_1 r))
      (store : put (.expr st cx (F.spec_object_put_4 l (F.ref_name_1 r) v (F.ref_strict_1 r)) out)) :
      Via put (.expr st cx (F.spec_put_value_2 (F.resvalue_ref_1 r) v) out)

theorem ObjectRef.via {put : Judgment → Prop} (target : a.val = PropertyRef.raw i word mode)
    (location : addr.val = loc i) (name : key.val = units word)
    (flagEq : b.val = flag mode) (clean : v.val.ok = true) :
    ObjectRef.Via put (.expr st cx (F.spec_put_value_2 a v) out) ↔
      put (.expr st cx (F.spec_object_put_4 addr key v b) out) := by
  constructor
  · intro run
    have code : (F.spec_put_value_2 a v).val =
        .node "spec_put_value" [PropertyRef.raw i word mode,v.val] := by
      change op {} _ [a.val,v.val] = _
      rw [target]
      exact node_eq r855 (both_ok (PropertyRef.clean _ _ _) clean)
    generalize F.spec_put_value_2 a v = e at run code
    cases run with
    | @property _ _ l x y _ _ base _ child =>
      obtain ⟨refEq,valEq⟩ := pair_args (unwrap r855 code).2
      have h := PropertyRef.recover (r := x) refEq
      rw [show l = addr from Subtype.ext ((PropertyRef.location h base).trans location.symm),
        show F.ref_name_1 x = key from Subtype.ext ((PropertyRef.key h).trans name.symm),
        show F.ref_strict_1 x = b from Subtype.ext ((PropertyRef.mode h).trans flagEq.symm),
        show y = v from Subtype.ext valEq] at child
      exact child
  · intro child
    let ref := F.ref_create_value_3 (F.value_object_1 addr) key b
    have cleanLoc : addr.val.ok = true := by simp [location,loc,T.ok]
    have h : ref.val = PropertyRef.raw i word mode :=
      PropertyRef.created ((Property.receiver cleanLoc).trans location) name flagEq
    rw [show a = F.resvalue_ref_1 ref from Subtype.ext (target.trans (PropertyRef.box h).symm)]
    refine .property (PropertyRef.property h) (PropertyRef.base h location)
      (PropertyRef.nonprimitive h) ?_
    rw [show F.ref_name_1 ref = key from Subtype.ext ((PropertyRef.key h).trans name.symm),
      show F.ref_strict_1 ref = b from Subtype.ext ((PropertyRef.mode h).trans flagEq.symm)]
    exact child

theorem ObjectRef.put (target : a.val = PropertyRef.raw i word mode)
    (location : addr.val = loc i) (name : key.val = units word)
    (flagEq : b.val = flag mode) (clean : v.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_put_value_2 a v) out) ↔
      Execution.Derives cfg (.expr st cx (F.spec_object_put_4 addr key v b) out) := by
  refine Iff.trans ?_ (ObjectRef.via (put := Execution.Derives cfg)
    target location name flagEq clean)
  constructor
  · intro run
    have code : (F.spec_put_value_2 a v).val =
        .node "spec_put_value" [PropertyRef.raw i word mode,v.val] := by
      change op {} _ [a.val,v.val] = _
      rw [target]
      exact node_eq r855 (both_ok (PropertyRef.clean _ _ _) clean)
    generalize F.spec_put_value_2 a v = e at run code ⊢
    cases Local.at_spec_put_value run code (quiet rfl) with
    | red_spec_ref_put_value_value _ _ val _ _ _ =>
      exact False.elim (PropertyRef.distinct (v := val) (pair_args (unwrap r855 code).2).1)
    | red_spec_ref_put_value_ref_a_1 _ _ x _ _ test _ _
    | red_spec_ref_put_value_ref_a_2 _ _ _ x _ test _ _ =>
      have h := PropertyRef.recover (r := x) (pair_args (unwrap r855 code).2).1
      exact False.elim (PropertyRef.resolved h test)
    | red_spec_ref_put_value_ref_b_has_primitive_base _ _ _ x _ _ _ _ test _ =>
      have h := PropertyRef.recover (r := x) (pair_args (unwrap r855 code).2).1
      exact False.elim (PropertyRef.nonprimitive h test)
    | red_spec_ref_put_value_ref_b_has_not_primitive_base _ _ _ _ _ _ prop base plain child =>
      exact .property prop base plain child
    | red_spec_ref_put_value_ref_c env _ _ x _ _ base _ =>
      have h := PropertyRef.recover (r := x) (pair_args (unwrap r855 code).2).1
      exact False.elim (PropertyRef.no_env h base)
  · intro via
    generalize F.spec_put_value_2 a v = req at via ⊢
    cases via with
    | property prop base plain store =>
      exact .red_spec_ref_put_value_ref_b_has_not_primitive_base _ _ _ _ _ _ prop base plain store

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ObjectRef.via
#print axioms JsProof.JSCert.Source.ObjectRef.put
