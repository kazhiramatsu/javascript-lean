import JSourceForInitReference

/-! Original identifier lookup for a root binding with a data property. -/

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


open Typed.Invariant.Script
open Switch (Exact direct)
variable {raised : E .t_out} {name : E .t_string} {ref : E .t_ref}
  {head : Local.Item} {rest : Local.Items} {a : T}
  {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}

open Local
variable {k location : T}

variable {w en co : Bool}

theorem Named.ref_has (binding : Named st word v w en co) (cfg : Input) (cx : E .t_execution_ctx) :
    Typed.Derives cfg (.expr st cx (F.spec_object_has_prop_2 Property.root
      (HeapReplay.key binding.text.1)) (F.out_ter_2 st F.true_0)) := by
  obtain ⟨o,tag,m,heap,slots,_⟩ := binding.table.heap
  have p := binding.present
  have readable := binding.table.readable
  have field := binding.field
  unfold Property.readOwn at field
  rw [heap.found] at field
  have lookup := readable.lookup
  rw [heap.found] at lookup
  have hit := Inherited.Layer.ordinary (word := word) heap slots.lookup lookup
  change o.own (.string word) = some (.data v w en co) at field
  rw [field] at hit
  have get := (Inherited.Path.hit hit).produce binding.text.1
    (key := HeapReplay.key binding.text.1) rfl cfg cx
  apply Typed.Derives.red_spec_object_has_prop st cx _ _ F.builtin_has_prop_default_0
  · exact has_method p.state p.pointer (node_eq (xs := []) r347 rfl)
      (node_eq (xs := []) r137 rfl) readable.has
  refine .red_spec_object_has_prop_1_default st cx _ _
    (DataGet.own st (.data v w en co)) _ get.reference ?_
  refine .red_spec_object_has_prop_2 st st cx _ F.true_0 ?_
  have present : (F.full_descriptor_some_1 (HeapReplay.attribute (.data v w en co))).val =
      .attr (.data v w en co) :=
    compute_eq r287 (single_ok (by simp [HeapReplay.attribute,T.ok])) rfl
  exact (ite_eq_right (Property.different present)).symm

theorem Named.ref_ask (binding : Named st word v w en co) (cfg : Input) (cx : E .t_execution_ctx) :
    Typed.Derives cfg (.expr st cx (F.spec_env_record_has_binding_2
      binding.binding.place.ptr binding.binding.place.key) (F.out_ter_2 st F.true_0)) :=
  .red_spec_env_record_has_binding _ _ _ _ _ _ binding.binding.test
    (.red_spec_env_record_has_binding_1_object _ _ _ _ _ _ _ (binding.ref_has cfg cx))

theorem Named.ref_resolution (binding : Named st word v w en co)
    (self : IsObj (getObj st.val (loc i))) (cfg : Input) (strict : Bool) :
    Typed.Derives cfg (.spec st (Receiver.context i strict)
      (F.spec_identifier_resolution_2 (Receiver.context i strict) binding.binding.place.key)
      (F.ret_2 st (binding.binding.place.ref strict))) := by
  let h := binding.binding.place
  let cx := Receiver.context i strict
  have res := binding.receiver_resolution (cfg := cfg) self strict
  have empty : (@F.nil_0 .t_env_loc).val = nilV := compute_eq (xs := []) r321 rfl rfl
  have ok : (@F.nil_0 .t_env_loc).val.ok = true := by rw [empty]; exact (Typed.Invariant.Source.nil (a:=.t_env_loc)).clean
  have path : (F.sym47 h.ptr F.nil_0).val = rootLex :=
    compute_eq r47 (both_ok h.live_key ok) (by rw [empty]; rfl)
  have term : F.spec_identifier_resolution_2 cx h.key =
      F.spec_lexical_env_get_identifier_ref_3 (F.sym47 h.ptr F.nil_0) h.key (Branch.bit strict) := by
    apply Subtype.ext
    change op {} "spec_identifier_resolution" [cx.val,units word] =
      op {} "spec_lexical_env_get_identifier_ref" [_,units word,flag strict]
    rw [Local.identify h.state res.context h.name res.mode,path,
      node_eq r766 (three_ok ((Receiver.root h.state).clean h.state) h.name.clean
        (Branch.boolean_clean _)),Receiver.binding]
    rfl
  rw [term]
  refine .red_spec_lexical_env_get_identifier_ref_cons _ _ _ _ _ _ _
    (.red_spec_lexical_env_get_identifier_ref_cons_1 _ _ _ _ _ _ _ _
      (binding.ref_ask cfg cx)
      (.red_spec_lexical_env_get_identifier_ref_cons_2_true _ _ _ _ _ _ _ _ ?_))
  exact Subtype.ext (h.built strict).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.ref_has
#print axioms JsProof.JSCert.Source.Named.ref_ask
#print axioms JsProof.JSCert.Source.Named.ref_resolution
