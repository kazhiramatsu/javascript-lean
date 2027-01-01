import JPreservationPropertyEdit

/-! Only the actual object_set_property guard identifies the post-state.
In particular the witness does not appeal to a presumed functional update. -/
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


theorem write_only (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_define_own_prop_write"
      [addr.val,units word,.attr (.data base true enum conf),.fields (edit item),t]) :
    out = F.out_ter_2 (heap.put valid (.data item true enum conf)) F.true_0 := by
  cases at_spec_object_define_own_prop_write run code (quiet rfl) with
  | red_spec_object_define_own_prop_write _ next _ ptr name prior desc _ attr changed set =>
    obtain ⟨eqPtr,eqName,eqRaw,eqDesc,_⟩ := Catch.quint (unwrap r824 code).2
    have oldEq : prior = Field.attr (.data base true enum conf) :=
      Subtype.ext (eqRaw.trans (Field.attr_val _).symm)
    rw [show ptr = addr from Subtype.ext eqPtr,
      show name = HeapReplay.key valid from Subtype.ext eqName,changed,oldEq,
      show desc = Field.desc (edit item) from Subtype.ext eqDesc,merge] at set
    rw [(heap.set_iff valid _ next).mp set]

theorem allowed_data (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_define_own_prop_6b"
      [addr.val,units word,.attr (.data base true enum conf),.fields (edit item),t]) :
    out = F.out_ter_2 (heap.put valid (.data item true enum conf)) F.true_0 := by
  cases at_spec_object_define_own_prop_6b run code (quiet rfl) with
  | red_spec_object_define_own_prop_6b_false_reject _ _ _ _ prior desc _ _ reject =>
    obtain ⟨_,_,eqRaw,eqDesc,_⟩ := Catch.quint (unwrap r795 code).2
    rw [data_value prior eqRaw,
      show desc = Field.desc (edit item) from Subtype.ext eqDesc] at reject
    exact False.elim (may_write reject)
  | red_spec_object_define_own_prop_6b_false_accept _ _ ptr name prior desc bit _ _ next =>
    obtain ⟨eqPtr,eqName,eqRaw,eqDesc,eqBit⟩ := Catch.quint (unwrap r795 code).2
    have ok := node_inputs code
    rw [(unwrap r795 code).2] at ok
    apply write_only (base := base) (t := t) heap valid next
    change op {} "spec_object_define_own_prop_write"
      [ptr.val,name.val,(F.attributes_data_of_1 prior).val,desc.val,bit.val] = _
    rw [eqPtr,eqName,eqRaw,eqDesc,eqBit]
    exact node_eq r824 ok

theorem route_data (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_define_own_prop_5"
      [addr.val,units word,.attr (.data base true enum conf),.fields (edit item),t]) :
    out = F.out_ter_2 (heap.put valid (.data item true enum conf)) F.true_0 := by
  cases at_spec_object_define_own_prop_5 run code (quiet rfl) with
  | red_spec_object_define_own_prop_5_generic _ _ _ _ _ desc _ _ generic =>
    have eqDesc := (Catch.quint (unwrap r793 code).2).2.2.2.1
    rw [show desc = Field.desc (edit item) from Subtype.ext eqDesc] at generic
    exact False.elim (not_generic _ generic)
  | red_spec_object_define_own_prop_5_a _ _ _ _ _ _ _ _ switching =>
    obtain ⟨_,_,eqRaw,eqDesc,_⟩ := Catch.quint (unwrap r793 code).2
    rw [eqRaw,eqDesc,no_switch] at switching
    contradiction
  | red_spec_object_define_own_prop_5_b _ _ ptr name prior desc bit _ _ next =>
    obtain ⟨eqPtr,eqName,eqRaw,eqDesc,eqBit⟩ := Catch.quint (unwrap r793 code).2
    have ok := node_inputs code
    rw [(unwrap r793 code).2] at ok
    apply allowed_data (base := base) (t := t) heap valid next
    change op {} "spec_object_define_own_prop_6b" [ptr.val,name.val,(F.attributes_data_of_1 prior).val,desc.val,bit.val] = _
    rw [eqPtr,eqName,eqRaw,eqDesc,eqBit]
    exact node_eq r795 ok
  | red_spec_object_define_own_prop_5_c _ _ _ _ _ desc _ _ accessor =>
    have eqDesc := (Catch.quint (unwrap r793 code).2).2.2.2.1
    rw [show desc = Field.desc (edit item) from Subtype.ext eqDesc] at accessor
    exact False.elim (not_accessor _ accessor)

end JsProof.JSCert.Typed.Invariant.Property
