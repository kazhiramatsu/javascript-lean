import JPreservationPropertySelect
import JPreservationLocalGet
import JPreservationGlobalWitness
import JSourceGetOnlyOutput

/-!
The [[CanPut]] continuation needs the precise writable bit. A prior Get
proof only recovers the stored value. Here the three descriptor flags,
the state and the non-accessor branch are all forced by the same reply.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}


structure Present (st : St) (addr : E .t_object_loc) (key : E .t_string)
    (d : Objects.Descriptor) : Prop where
  state : StateOK st.val
  lookup : ∃ word, key.val = units word ∧ DescriptorAt st.val addr.val word (some d)

variable {desc : Objects.Descriptor}

theorem Present.pointer (p : Present st addr key desc) : addr.val.ok = true := by
  obtain ⟨_,_,atKey⟩ := p.lookup
  exact atKey.valid

theorem Present.name (p : Present st addr key desc) : key.val.ok = true := by
  obtain ⟨word,eq,_⟩ := p.lookup
  rw [eq]
  exact text_clean word

theorem Present.own (p : Present st addr key desc) :
    Query cfg st cx .t_full_descriptor (.node "spec_object_get_own_prop" [addr.val,key.val])
      (answer st.val (.attr desc)) := by
  obtain ⟨word,eq,atKey⟩ := p.lookup
  constructor
  · refine ⟨F.spec_object_get_own_prop_2 addr key,DataGet.own st desc,
      node_eq r832 (both_ok p.pointer p.name),StringOwn.emitted p.state.clean desc,?_⟩
    apply Execution.Derives.red_spec_object_get_own_prop st cx addr key F.builtin_get_own_prop_default_0
    · exact has_method p.state p.pointer (node_eq (xs := []) r343 rfl)
        (node_eq (xs := []) r132 rfl) atKey.getOwn
    apply Execution.Derives.red_spec_object_get_own_prop_1_default st cx addr key
      (HeapReplay.option (some desc))
    · change op {} "object_property" [st.val,addr.val,key.val,(HeapReplay.option (some desc)).val] = yes
      rw [eq,HeapReplay.option_val]
      exact (atKey.probe _).mpr
        ⟨Catch.four_ok p.state.clean p.pointer (text_clean _) (Script.Global.opt_clean _),rfl⟩
    exact .red_spec_object_get_own_prop_2_some_data st cx addr key (HeapReplay.attribute desc)
  · intro _ _ run code
    rw [eq] at code
    exact own_known p.state atKey run code

theorem Present.reply (p : Present st addr key desc) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 addr key)
      (DataGet.own st desc)) :=
  (p.own.iff (node_eq r832 (both_ok p.pointer p.name))).mpr
    (StringOwn.emitted p.state.clean desc)

theorem exact_data {a : E .t_attributes_data}
    (same : op {} "full_descriptor_some" [(F.attributes_data_of_1 a).val] =
      .attr (.data base w enum conf)) :
    a = Field.data base w enum conf := by
  obtain ⟨d,eq,raw⟩ := UniqueGet.some_shape (F.attributes_data_of_1 a)
    (d := some (.data base w enum conf)) same
  cases eq
  have clean := single_arg (show (op {} "attributes_data_of" [a.val]).ok = true by
    change (F.attributes_data_of_1 a).val.ok = true
    rw [raw]; simp [T.ok])
  have identity : (F.attributes_data_of_1 a).val = a.val :=
    compute_eq r100 (single_ok clean) rfl
  exact Subtype.ext (identity.symm.trans raw)

theorem no_accessor (a : E .t_attributes_accessor) :
    op {} "full_descriptor_some" [(F.attributes_accessor_of_1 a).val] ≠
      .attr (.data base w enum conf) :=
  UniqueGet.no_accessor a (d := some (.data base w enum conf)) .data

theorem no_missing {a : St} :
    (F.ret_2 a F.full_descriptor_undef_0).val ≠ answer s (.attr desc) := by
  intro same
  change op {} "ret" [a.val,F.full_descriptor_undef_0.val] = _ at same
  rw [compute_eq (v := answer _ _) r486 (node_inputs same) rfl,
    Script.Global.missing_node] at same
  cases (pair_args (T.node.inj same).2).2

theorem writable : (F.attributes_data_writable_1 (Field.data base w enum conf)).val = flag w :=
  compute_eq (xs := [.attr (.data base w enum conf)]) r106 (single_ok (by simp [T.ok])) rfl

end JsProof.JSCert.Typed.Invariant.Property
