import JPreservationPropertyRead

/-! Existence of a data property is independent of the value in the
    descriptor. An own property with value undefined still counts. -/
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

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)

open Script.Global (at_spec_object_has_prop at_spec_object_has_prop_1 at_spec_object_has_prop_2)
variable {desc : Descriptor}

theorem different {a : E .t_full_descriptor} (hit : a.val = .attr desc) :
    a ≠ F.full_descriptor_undef_0 := by
  intro missing
  rw [missing,Script.Global.missing_node] at hit
  cases hit

theorem has_result (state : StateOK st.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_has_prop_2" [answer st.val (.attr desc)]) :
    out.val = normalOut st.val yes := by
  cases at_spec_object_has_prop_2 run code (quiet rfl) with
  | red_spec_object_has_prop_2 _ next _ raw _ picked =>
    obtain ⟨same,data⟩ := read_answer (singleton (unwrap r843 code).2)
    rw [show next = st from Subtype.ext same,picked,choose,ite_eq_right (different (a := raw) data)]
    exact bit_out (b := true) state on

theorem Present.has_default (p : Present st addr key desc) (slots : Readable st addr)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_has_prop_1" [atom "builtin_has_prop_default",
      addr.val,key.val]) :
    out.val = normalOut st.val yes := by
  cases at_spec_object_has_prop_1 run code (quiet rfl) with
  | red_spec_object_has_prop_1_default _ _ ptr name first _ read next =>
    obtain ⟨_,locEq,textEq⟩ := triple (unwrap r842 code).2
    have result := (p.property slots).force read (by
      change op {} "spec_object_get_prop" [ptr.val,name.val] = _
      rw [locEq,textEq]
      exact node_eq r835 (both_ok p.pointer p.name))
    apply has_result (desc := desc) p.state next
    change op {} "spec_object_has_prop_2" [first.val] = _
    rw [result]
    exact node_eq r843 (single_ok (result_ok p.state desc))

theorem Present.has (p : Present st addr key desc) (slots : Readable st addr) :
    Response cfg st cx (.node "spec_object_has_prop" [addr.val,key.val])
      (normalOut st.val yes) := by
  constructor
  · refine ⟨F.spec_object_has_prop_2 addr key,F.out_ter_2 st F.true_0,
      node_eq r841 (both_ok p.pointer p.name),bit_out (b := true) p.state on,?_⟩
    apply Execution.Derives.red_spec_object_has_prop st cx addr key F.builtin_has_prop_default_0
    · exact has_method p.state p.pointer (node_eq (xs := []) r347 rfl)
        (node_eq (xs := []) r137 rfl) slots.has
    refine .red_spec_object_has_prop_1_default st cx addr key (DataGet.own st desc) _ ?_ ?_
    · exact ((p.property slots).iff (node_eq r835 (both_ok p.pointer p.name))).mpr
        (StringOwn.emitted p.state.clean desc)
    refine .red_spec_object_has_prop_2 st st cx _ F.true_0 ?_
    have hit : (F.full_descriptor_some_1 (HeapReplay.attribute desc)).val = .attr desc :=
      compute_eq r287 (single_ok (by simp [HeapReplay.attribute,T.ok])) rfl
    exact (ite_eq_right (different hit)).symm
  · intro term o run code
    cases at_spec_object_has_prop run code (quiet rfl) with
    | red_spec_object_has_prop _ _ ptr name impl _ slotTest next =>
      obtain ⟨locEq,textEq⟩ := pair_args (unwrap r841 code).2
      have guard : op {} "object_method"
          [F.object_has_prop__0.val,st.val,ptr.val,impl.val] = yes := slotTest
      have tag : F.object_has_prop__0.val = atom "object_has_prop_" := node_eq (xs := []) r347 rfl
      rw [locEq,tag] at guard
      have hit := ((method _ _ _ _).mp guard).2.trans slots.has
      apply p.has_default slots next
      change op {} "spec_object_has_prop_1" [impl.val,ptr.val,name.val] = _
      rw [locEq,textEq,hit]
      exact node_eq r842 (three_ok (atom_clean _) p.pointer p.name)

end JsProof.JSCert.Typed.Invariant.Property
