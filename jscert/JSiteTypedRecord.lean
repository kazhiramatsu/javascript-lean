import JSiteTyped
import JProofStore
import JProofSyntaxOps

/-!
Readable shapes from typing plus cleanliness, for use before a guard.
An object or address can be decoded here without a liveness claim.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total SiteModel
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem objectFits (x : E .t_object) (ok : x.val.ok = true) : Site.Fits x :=
  Site.objectRep ((typed x.property ok).valid ok)

theorem readPrototype (x : E .t_object) (ok : x.val.ok = true) :
    Safe (F.object_proto__1 x) := by
  have layout : Record x.val := typed x.property ok
  exact total_object_proto__1 x ok (layout.valid ok) layout.mapped

theorem readClass (x : E .t_object) (ok : x.val.ok = true) :
    Safe (F.object_class__1 x) := by
  have layout : Record x.val := typed x.property ok
  exact total_object_class__1 x ok (layout.valid ok) layout.mapped

theorem readExtensible (x : E .t_object) (ok : x.val.ok = true) :
    Safe (F.object_extensible__1 x) := by
  have layout : Record x.val := typed x.property ok
  exact total_object_extensible__1 x ok (layout.valid ok) layout.mapped

theorem readPrimitive (x : E .t_object) (ok : x.val.ok = true) :
    Safe (F.object_prim_value__1 x) := by
  have layout : Record x.val := typed x.property ok
  exact total_object_prim_value__1 x ok (layout.valid ok) layout.mapped

theorem readOwn (x : E .t_object) (ok : x.val.ok = true) :
    Safe (F.object_get_own_prop__1 x) := by
  have layout : Record x.val := typed x.property ok
  exact total_object_get_own_prop__1 x ok (layout.valid ok) layout.mapped

theorem stateFits (x : E .t_state) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨o,e,i,eq,_⟩ := Frame.isLive (typed x.property) ok
  unfold Site.Fits
  rw [eq] at ok ⊢
  apply rep_iff.mpr
  refine ⟨ok,⟨o,e,i,rfl⟩,?_⟩
  have tag : route "state" 3 ≠ some ("state",3,"node") := by decide +kernel
  intro _ _ edge
  cases edge with
  | operand _ _ hit => exact False.elim (tag hit)

theorem contextFits (x : E .t_execution_ctx) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨l,v,t,b,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq] at ok ⊢
  apply rep_iff.mpr
  refine ⟨ok,⟨rfl,rfl⟩,?_⟩
  have tag : route "ctx" 4 ≠ some ("ctx",4,"node") := by decide +kernel
  intro _ _ edge
  cases edge with
  | operand _ _ hit => exact False.elim (tag hit)

theorem locationFits (x : E .t_object_loc) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨i,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq] at ok ⊢
  apply rep_iff.mpr
  refine ⟨ok,⟨i,rfl⟩,?_⟩
  intro _ _ edge
  cases edge

theorem preFits (x : E .t_prealloc) (ok : x.val.ok = true) : Site.Fits x := by
  obtain ⟨i,eq⟩ := typed x.property ok
  unfold Site.Fits
  rw [eq] at ok ⊢
  apply rep_iff.mpr
  refine ⟨ok,⟨i,rfl⟩,?_⟩
  intro _ _ edge
  cases edge

theorem safeError (e : E .t_native_error) (ok : e.val.ok = true) :
    Safe (F.prealloc_native_error_1 e) := by
  obtain ⟨k,eq,name⟩ := typed e.property ok
  exact total_prealloc_native_error_1 e ok k eq name

theorem safeErrorProto (e : E .t_native_error) (ok : e.val.ok = true) :
    Safe (F.prealloc_native_error_proto_1 e) := by
  obtain ⟨k,eq,name⟩ := typed e.property ok
  exact total_prealloc_native_error_proto_1 e ok k eq name

theorem safeDeclare (s : E .t_state) (l : E .t_env_loc) (x : E .t_string)
    (m : E .t_mutability) (v : E .t_value)
    (hs : s.val.ok = true) (hl : l.val.ok = true) (hx : x.val.ok = true)
    (hm : m.val.ok = true) (hv : v.val.ok = true) :
    Safe (F.env_record_write_decl_env_5 s l x m v) := by
  have frame := typed s.property
  have width : 1 < s.val.args.length := by
    rw [Site.widthState s (stateFits s hs)]
    decide
  exact total_env_record_write_decl_env_5 s l x m v hs hl hx hm hv width
    (Frame.width frame) (Frame.declared frame l.val)

end JsProof.JSCert.Typed.Stored
