import JSiteDataLimit
import JSourceGetProperty

/-!
Read an own descriptor from the current heap, with the three ordinary
internal methods selected from that very object. The result depends on
the actual value in the property table. Its flags may be arbitrary.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s : State} {l : E .t_object_loc} {key : E .t_string}
  {name : Text} {c m : T} {o : Objects.Object} {v : Objects.Value} {w e a : Bool}

structure Ordinary (x : T) : Prop where
  own : slot x "object_get_own_prop_" = atom "builtin_get_own_prop_default"
  property : slot x "object_get_prop_" = atom "builtin_get_prop_default"
  get : slot x "object_get_" = atom "builtin_get_default"

theorem Ordinary.put (h : Ordinary (record o c m)) (name : Text) (d : Objects.Descriptor) :
    Ordinary (record (o.put (.string name) d) c m) := ⟨h.own,h.property,h.get⟩

theorem current (ready : HeapReplay.Ready s l o c m) (ordinary : Ordinary (record o c m))
    (valid : Text.Valid name) (found : o.own (.string name) = some (.data v w e a))
    (cfg : Input) (cx : Typed.Context) :
    DataGet.Both cfg (.expr s cx (F.spec_object_get_2 l (HeapReplay.key valid))
      (DataGet.result s v w e a)) := by
  apply DataGet.access (DataGet.methods ready ordinary.property ordinary.get)
  apply DataGet.property (DataGet.methods ready ordinary.property ordinary.get)
  have method : holds (F.object_method_4 F.object_get_own_prop__0 s l
      F.builtin_get_own_prop_default_0) :=
    ready.method (node_eq (xs := []) r343 rfl) (node_eq (xs := []) r132 rfl) ordinary.own
  let d := Objects.Descriptor.data v w e a
  have hit := (ready.property_iff valid (some d)).mpr found
  constructor
  · exact .red_spec_object_get_own_prop s cx l _ _ _ method
      (.red_spec_object_get_own_prop_1_default s cx l _ _ _ hit
        (.red_spec_object_get_own_prop_2_some_data s cx l _ (HeapReplay.attribute d)))
  · exact .red_spec_object_get_own_prop s cx l _ _ _ method
      (.red_spec_object_get_own_prop_1_default s cx l _ _ _ hit
        (.red_spec_object_get_own_prop_2_some_data s cx l _ (HeapReplay.attribute d)))

theorem ordinary_input {cx : Typed.Context} {i : Nat} (hs : StateOK s.val)
    (hc : Context s.val cx.val) (ready : HeapReplay.Ready s l o c m)
    (ptr : l.val = loc i) (good : Text.Representable name) (out : E .t_out) :
    InputOK (.expr s cx (F.spec_object_get_2 l (HeapReplay.key good.1)) out) := by
  apply entered hs hc
  have live := (hs.domain _).mpr (bound_record ready.found)
  rw [ptr] at live
  change Code _ _ (op {} "spec_object_get" [l.val,units name])
  rw [ptr,node_eq (k:="spec_object_get") (xs:=[loc i,units name]) r828 (by simp [loc,units,T.ok])]
  exact .node (.group26 .spec_object_get_2) r828
    (.args (.object live) (.args (.source (.text ⟨_,rfl,good⟩)) .noArgs))

theorem ordinary_output (hs : StateOK s.val) (cx : Typed.Context)
    (l : E .t_object_loc) (key : E .t_string) (v : Objects.Value) (w e a : Bool) :
    OutputOK (.expr s cx (F.spec_object_get_2 l key) (DataGet.result s v w e a)) ↔
    Value s.val (.val v) := by
  change ((DataGet.result s v w e a).val.ok = true ∧ Outcome (DataGet.result s v w e a).val) ↔ _
  rw [DataGet.normal hs.clean]
  constructor
  · exact fun ok => ok.2.payload rfl
  · intro ok
    have out : Outcome (.node "out_ter" [s.val,result "normal" (.val v)]) :=
      .terminated hs (.normal (.value ok))
    exact ⟨out.clean,out⟩

end JsProof.JSCert.Typed.Invariant.PropertyRead
