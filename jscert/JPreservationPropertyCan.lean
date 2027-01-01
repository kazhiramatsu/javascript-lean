import JPreservationPropertyField

/-! Ordinary [[CanPut]] on an own data property returns the stored
writable flag. Both values are possible. The proof covers all finite
Execution derivations with the given input, not only the witness. -/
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


theorem result_ok (state : StateOK s) (d : Objects.Descriptor) :
    (answer s (.attr d)).ok = true := by simp [answer,T.ok,state.clean]

theorem can_result (state : StateOK st.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_can_put_2" [l,k,
      answer st.val (.attr (.data base w enum conf))]) :
    out.val = normalOut st.val (flag w) := by
  cases at_spec_object_can_put_2 run code (quiet rfl) with
  | red_spec_object_can_put_2_accessor _ _ _ _ _ a =>
    exact False.elim (no_accessor a (UniqueGet.returned (triple (unwrap r776 code).2).2.2).2)
  | red_spec_object_can_put_2_data first _ _ _ _ a bit equal =>
    obtain ⟨same,raw⟩ := UniqueGet.returned (triple (unwrap r776 code).2).2.2
    have yes : first = st := Subtype.ext same
    rw [yes,equal,exact_data (a := a) raw]
    exact bit_out state writable
  | red_spec_object_can_put_2_undef _ first =>
    exact False.elim (no_missing (a := first) (triple (unwrap r776 code).2).2.2)

theorem Present.can_default (p : Present st addr key (.data base w enum conf))
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_can_put_1"
      [atom "builtin_can_put_default",addr.val,key.val]) :
    out.val = normalOut st.val (flag w) := by
  cases at_spec_object_can_put_1 run code (quiet rfl) with
  | red_spec_object_can_put_1_default _ _ ptr name _ prior own child =>
    obtain ⟨_,locEq,keyEq⟩ := triple (unwrap r775 code).2
    have result := (p.own (cfg := cfg) (cx := cx)).force own (by
      change op {} "spec_object_get_own_prop" [ptr.val,name.val] = _
      rw [locEq,keyEq]
      exact node_eq r832 (both_ok p.pointer p.name))
    apply can_result (l := addr.val) (k := key.val) (base := base) (enum := enum)
      (conf := conf) p.state child
    change op {} "spec_object_can_put_2" [ptr.val,name.val,prior.val] = _
    rw [locEq,keyEq,result]
    exact node_eq r776 (three_ok p.pointer p.name (result_ok p.state _))

theorem Present.can_put (p : Present st addr key (.data base w enum conf))
    (ordinary : slot (getObj st.val addr.val) "object_can_put_" =
      atom "builtin_can_put_default") :
    Response cfg st cx (.node "spec_object_can_put" [addr.val,key.val])
      (normalOut st.val (flag w)) := by
  constructor
  · let a := Field.data base w enum conf
    refine ⟨F.spec_object_can_put_2 addr key,F.out_ter_2 st (F.attributes_data_writable_1 a),
      node_eq r774 (both_ok p.pointer p.name),bit_out p.state writable,?_⟩
    apply Execution.Derives.red_spec_object_can_put st cx addr key F.builtin_can_put_default_0
    · exact has_method p.state p.pointer (node_eq (xs := []) r328 rfl)
        (node_eq (xs := []) r121 rfl) ordinary
    refine .red_spec_object_can_put_1_default st cx addr key _ _ p.reply ?_
    rw [← DataGet.dret p.state.clean]
    exact .red_spec_object_can_put_2_data st st cx addr key a _ rfl
  · intro term o run code
    cases at_spec_object_can_put run code (quiet rfl) with
    | red_spec_object_can_put _ _ ptr name methodId _ test child =>
      obtain ⟨locEq,keyEq⟩ := pair_args (unwrap r774 code).2
      have guard : op {} "object_method"
          [F.object_can_put__0.val,st.val,ptr.val,methodId.val] = yes := test
      have tag : F.object_can_put__0.val = atom "object_can_put_" := node_eq (xs := []) r328 rfl
      rw [locEq,tag] at guard
      have picked := ((method _ _ _ _).mp guard).2.trans ordinary
      apply p.can_default child
      change op {} "spec_object_can_put_1" [methodId.val,ptr.val,name.val] = _
      rw [picked,locEq,keyEq]
      exact node_eq r775 (three_ok (atom_clean _) p.pointer p.name)

end JsProof.JSCert.Typed.Invariant.Property
