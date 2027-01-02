import JSourceArgumentsLength

/-! Both restricted property names use the same nonconfigurable accessor pair. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)


open WithStmt (pointer boxed_value pointer_clean)

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

open Objects (Descriptor Object)
open Script.Global (text_clean atom_clean)
variable {o : Object} {desc : Descriptor} {word : Values.Text}
  {ptr : E .t_object_loc} {fail : E .t_bool} {fields : E .t_descriptor}
  {scope : E (.seq .t_env_loc)} {vs : List Flow.Val} {s t : T}

open Erasure (Payload payload_literal)

variable {attr : E .t_attributes} {result : E .t_out} {bit : E .t_bool}

def ArgObject.caller : Values.Text := [99,97,108,108,101,114]
def ArgObject.callee : Values.Text := [99,97,108,108,101,101]

theorem ArgObject.caller_ok : Values.Text.Valid ArgObject.caller := by
  intro n h
  simp [ArgObject.caller] at h
  omega

theorem ArgObject.callee_ok : Values.Text.Valid ArgObject.callee := by
  intro n h
  simp [ArgObject.callee] at h
  omega

theorem ArgObject.caller_word : F.lit21.val = units ArgObject.caller := by
  change op {} "\"caller\"" [] = _
  unfold op
  rfl

theorem ArgObject.callee_word : F.lit20.val = units ArgObject.callee := by
  change op {} "\"callee\"" [] = _
  unfold op
  rfl

def ArgObject.throwing := F.value_object_1 F.prealloc_throw_type_error_0
def ArgObject.denied : E .t_attributes :=
  F.attributes_accessor_intro_4 ArgObject.throwing ArgObject.throwing F.false_0 F.false_0

theorem ArgObject.throw_eq : ArgObject.throwing.val = loc 73 := by
  change op {} "value_object" [F.prealloc_throw_type_error_0.val] = _
  rw [thrower_identity]
  exact compute_eq r1015 (single_ok (by simp [loc,T.ok])) rfl

theorem ArgObject.denied_eq : ArgObject.denied.val = .attr Accessor.restricted :=
  Accessor.restricted_value

theorem ArgObject.denied_fields (raw : attr.val = .attr Accessor.restricted) :
    F.descriptor_of_attributes_1 attr = HeapReplay.fields Accessor.restricted := by
  have eq : attr = Field.attr Accessor.restricted :=
    Subtype.ext (raw.trans (Field.attr_val _).symm)
  rw [eq]
  exact Field.as_full _

theorem ArgObject.Layout.protected (h : ArgObject.Layout st n o) :
    LiveDescriptor st.val Accessor.restricted := ⟨h.thrower,h.thrower⟩

theorem ArgObject.positive (state : StateOK st.val) :
    (F.out_ter_2 st F.true_0).val = normalOut st.val yes :=
  bit_out state (b:=true) true_bit

theorem ArgObject.recover (eq : (F.out_ter_2 post bit).val = normalOut st.val yes) :
    post = st := Subtype.ext (read_normal eq).1

theorem ArgObject.Layout.finish (h : ArgObject.Layout st n o) :
    Response cfg post cx (.node "spec_create_arguments_object_4"
      [ArgObject.addr n,normalOut st.val yes]) (normalOut st.val (ArgObject.addr n)) := by
  have code : (F.spec_create_arguments_object_4_2 (pointer n) (F.out_ter_2 st F.true_0)).val =
      .node "spec_create_arguments_object_4" [ArgObject.addr n,normalOut st.val yes] := by
    change op {} "spec_create_arguments_object_4" [ArgObject.addr n,(F.out_ter_2 st F.true_0).val] = _
    rw [ArgObject.positive h.state]
    exact node_eq r676 (both_ok (pointer_clean _) (normal_ok h.state (.primitive (.boolean true))))
  have done := Immutable.returned h.state h.live
  refine ⟨⟨_,_,code,done,.red_spec_create_arguments_object_4 post cx (pointer n) st F.true_0⟩,?_⟩
  intro e out run input
  cases at_spec_create_arguments_object_4 run input
    (quiet_normal rfl h.state (.value (.primitive (.boolean true)))) with
  | red_spec_create_arguments_object_4 _ _ l next b =>
    obtain ⟨p,s⟩ := pair_args (unwrap r676 input).2
    have same : l = pointer n := Subtype.ext p
    have state : next = st := ArgObject.recover (bit:=b) s
    rw [same,state]
    exact done

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.caller_ok
#print axioms JsProof.JSCert.Source.ArgObject.callee_ok
#print axioms JsProof.JSCert.Source.ArgObject.caller_word
#print axioms JsProof.JSCert.Source.ArgObject.callee_word
#print axioms JsProof.JSCert.Source.ArgObject.throw_eq
#print axioms JsProof.JSCert.Source.ArgObject.denied_eq
#print axioms JsProof.JSCert.Source.ArgObject.denied_fields
#print axioms JsProof.JSCert.Source.ArgObject.Layout.protected
#print axioms JsProof.JSCert.Source.ArgObject.positive
#print axioms JsProof.JSCert.Source.ArgObject.recover
#print axioms JsProof.JSCert.Source.ArgObject.Layout.finish
