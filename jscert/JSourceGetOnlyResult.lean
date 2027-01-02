import JSourceGetOnlyBuild

/-! An arbitrary finite prototype walk returning a data descriptor or
      ending at null. Every repaired derivation returns the same value
      in the original state. The independent reference has a witness. -/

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

theorem Inherited.Path.valid (path : Inherited.Path st word l d) :
    st.val.ok = true ∧ l.val.ok = true := by
  cases path with
  | hit layer | root layer | next layer _ => exact ⟨layer.slots.1,layer.slots.2.1⟩

theorem Inherited.Path.unique {other : Option Descriptor} (path : Inherited.Path st word l d)
    (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx)
    (alternative : Inherited.Path st word l other) : d = other := by
  have full := alternative.produce valid (key:=HeapReplay.key valid) rfl cfg cx
  have exactReply := path.forced valid full.execution (by
    change op {} "spec_object_get_prop" [l.val,units word] = _
    exact node_eq r835 (both_ok path.valid.2 (text_clean _)))
  exact StringOwn.reply_inj (exactReply.symm.trans (Inherited.represents path.valid.1 other))

theorem Inherited.Path.methods (path : Inherited.Path st word l d)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default") :
    DataGet.Methods st l := by
  refine ⟨path.valid.1,?_,?_⟩
  · cases path with
    | hit layer | root layer | next layer _ => exact layer.dispatch
  · change op {} "object_method"
      [F.object_get__0.val,st.val,l.val,F.builtin_get_default_0.val] = yes
    have name : F.object_get__0.val = atom "object_get_" := node_eq (xs:=[]) r342 rfl
    have tag : F.builtin_get_default_0.val = atom "builtin_get_default" :=
      node_eq (xs:=[]) r129 rfl
    rw [name,tag]
    exact (method _ _ _ _).mpr
      ⟨Catch.four_ok (atom_clean _) path.valid.1 path.valid.2 (atom_clean _),get.symm⟩

theorem Inherited.Path.witness (path : Inherited.Path st word l d)
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default")
    (yields : UniqueGet.Yields d v) (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ out, DataGet.Both cfg (.expr st cx (F.spec_object_get_2 l key) out) ∧
      out.val = normalOut st.val (.val v) := by
  have methods := path.methods get
  have property := path.produce valid name cfg cx
  cases yields with
  | @data v w e f =>
    exact ⟨_,DataGet.access (v:=v) (w:=w) (e:=e) (f:=f) methods property,
      DataGet.normal methods.clean v w e f⟩
  | none =>
    let result := F.out_ter_2 st (F.res_normal_1 (F.resvalue_value_1 (F.value_prim_1 F.undef_0)))
    have tail : DataGet.Both cfg (.expr st cx
        (F.spec_object_get_2_2 l (DataGet.missing st)) result) := by
      rw [← (DataGet.empty methods.clean).1]
      exact ⟨.red_spec_object_get_2_undef st st cx _,.red_spec_object_get_2_undef st st cx _⟩
    refine ⟨result,?_,DataGet.undefined methods.clean⟩
    constructor
    · refine .red_spec_object_get st cx l key _ _ methods.get ?_
      exact .red_spec_object_get_1_default st cx _ l key _ _ property.reference tail.reference
    · refine .red_spec_object_get st cx l key _ _ methods.get ?_
      exact .red_spec_object_get_1_default st cx _ l key _ _ property.execution tail.execution

theorem Inherited.Path.iff (path : Inherited.Path st word l d)
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default")
    (yields : UniqueGet.Yields d v) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      out.val = normalOut st.val (.val v) := by
  constructor
  · intro ran
    apply UniqueGet.via_receiver (path.at_receiver valid get) yields ran
    change op {} "spec_object_get" [l.val,key.val] = _
    rw [name]
    exact node_eq r828 (both_ok path.valid.2 (text_clean _))
  · intro eq
    obtain ⟨z,actual,normal⟩ := path.witness valid name get yields cfg cx
    have same : z = out := Subtype.ext (normal.trans eq.symm)
    exact same ▸ actual.execution

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.Path.valid
#print axioms JsProof.JSCert.Source.Inherited.Path.unique
#print axioms JsProof.JSCert.Source.Inherited.Path.methods
#print axioms JsProof.JSCert.Source.Inherited.Path.witness
#print axioms JsProof.JSCert.Source.Inherited.Path.iff
