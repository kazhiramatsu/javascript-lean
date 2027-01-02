import JSourceGetOnlyPath

/-! Construct both the original and the repaired property derivations.
      The descriptor returned by the path can differ from the local reply. -/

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

def Inherited.reply (st : E .t_state) : Option Descriptor → Getter
  | none => DataGet.missing st
  | some desc => DataGet.own st desc

theorem Inherited.represents (safe : st.val.ok = true) (d : Option Descriptor) :
    (Inherited.reply st d).val = answer st.val (readDescriptor d) := by
  cases d with
  | none => exact (DataGet.empty safe).2
  | some desc => exact StringOwn.emitted safe desc

theorem Inherited.Layer.local_read (layer : Inherited.Layer st l word d parent)
    (valid : Text.Valid word) (name : key.val = units word) (cfg : Input) (cx : E .t_execution_ctx) :
    DataGet.Both cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) (Inherited.reply st d)) := by
  obtain ⟨k,r,raw,ref,exec,obs⟩ := layer.table valid cfg cx
  have spelling : k = key := Subtype.ext (raw.trans name.symm)
  have same : r = Inherited.reply st d :=
    Subtype.ext (obs.trans (Inherited.represents layer.slots.1 d).symm)
  subst k r
  exact ⟨ref,exec⟩

theorem Inherited.Layer.compose {result : Option Descriptor}
    (layer : Inherited.Layer st l word d parent) (valid : Text.Valid word)
    (name : key.val = units word)
    (rest : DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2_3 l key (Inherited.reply st d))
      (Inherited.reply st result))) :
    DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2 l key) (Inherited.reply st result)) := by
  have first := layer.local_read valid name cfg cx
  constructor
  · refine .red_spec_object_get_prop st cx l key _ _ layer.dispatch ?_
    exact .red_spec_object_get_prop_1_default st cx l key _ _ first.reference rest.reference
  · refine .red_spec_object_get_prop st cx l key _ _ layer.dispatch ?_
    exact .red_spec_object_get_prop_1_default st cx l key _ _ first.execution rest.execution

theorem Inherited.Link.edge {value : E .t_value} (link : Inherited.Link st l parent)
    (clean : value.val.ok = true) (actual : value.val = (parent.map loc).getD nullV) :
    holds (F.object_proto_3 st l value) :=
  (proto _ _ _).mpr ⟨three_ok link.clean link.pointer clean,
    actual.trans link.actual.symm⟩

theorem Inherited.ending (layer : Inherited.Layer st l word none none)
    (cfg : Input) (cx : E .t_execution_ctx) (key : E .t_string) :
    DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2_3 l key (DataGet.missing st))
      (DataGet.missing st)) := by
  have null : (F.value_prim_1 F.null_0).val = nullV := null_value
  have edge := layer.link.edge (by rw [null];simp [nullV,T.ok]) null
  have rest : DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_3_3 l key F.null_0)
      (DataGet.missing st)) := by
    rw [← (DataGet.empty layer.slots.1).1]
    exact ⟨.red_spec_object_get_prop_3_null st cx l key,
      .red_spec_object_get_prop_3_null st cx l key⟩
  exact ⟨.red_spec_object_get_prop_2_undef st st cx l key _ _ edge rest.reference,
    .red_spec_object_get_prop_2_undef st st cx l key _ _ edge rest.execution⟩

theorem Inherited.inherit (link : Inherited.Link st l (some i))
    (tail : DataGet.Both cfg (.spec st cx
      (F.spec_object_get_prop_2 (addressOf i) key) (Inherited.reply st d))) :
    DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2_3 l key (DataGet.missing st))
      (Inherited.reply st d)) := by
  have value : (F.value_object_1 (addressOf i)).val = loc i :=
    ptr_node (x:=loc i) (by simp [loc,T.ok])
  have edge := link.edge (by rw [value];simp [loc,T.ok]) value
  exact ⟨.red_spec_object_get_prop_2_undef st st cx l key _ _ edge
      (.red_spec_object_get_prop_3_not_null st cx l key (addressOf i) _ tail.reference),
    .red_spec_object_get_prop_2_undef st st cx l key _ _ edge
      (.red_spec_object_get_prop_3_not_null st cx l key (addressOf i) _ tail.execution)⟩

theorem Inherited.Path.produce (path : Inherited.Path st word l d)
    (valid : Text.Valid word) (name : key.val = units word) (cfg : Input) (cx : E .t_execution_ctx) :
    DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2 l key) (Inherited.reply st d)) := by
  induction path with
  | @hit ptr attr _ layer =>
    apply layer.compose valid name
    exact ⟨.red_spec_object_get_prop_2_not_undef st st cx ptr key (HeapReplay.attribute attr),
      .red_spec_object_get_prop_2_not_undef st st cx ptr key (HeapReplay.attribute attr)⟩
  | root layer => exact layer.compose valid name (Inherited.ending layer cfg cx key)
  | next layer _ ih => exact layer.compose valid name (Inherited.inherit layer.link ih)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.represents
#print axioms JsProof.JSCert.Source.Inherited.Layer.local_read
#print axioms JsProof.JSCert.Source.Inherited.Layer.compose
#print axioms JsProof.JSCert.Source.Inherited.Link.edge
#print axioms JsProof.JSCert.Source.Inherited.ending
#print axioms JsProof.JSCert.Source.Inherited.inherit
#print axioms JsProof.JSCert.Source.Inherited.Path.produce
