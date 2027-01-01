import JPreservationPropertyCommit

/-!
An equal value stops at step 6 of 8.12.9. There is then no storage
operation, so we preserve the original concrete state as well as the
ordinary object's observable contents. A different value must reach
the write continuation, even on a non-configurable writable property.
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

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)


def edited (heap : HeapReplay.Ready st addr obj c m) (valid : Values.Text.Valid word)
    (base item : Objects.Value) (enum conf : Bool) : St :=
  if base = item then st else heap.put valid (.data item true enum conf)

theorem flags_unchanged (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_define_own_prop_4"
      [addr.val,units word,.attr (.data base true enum conf),.fields (edit item),t]) :
    out = F.out_ter_2 (heap.put valid (.data item true enum conf)) F.true_0 := by
  cases at_spec_object_define_own_prop_4 run code (quiet rfl) with
  | red_spec_object_define_own_prop_4_reject _ _ _ _ attr desc _ _ reject =>
    obtain ⟨_,_,eqRaw,eqDesc,_⟩ := Catch.quint (unwrap r792 code).2
    rw [show attr = Field.attr (.data base true enum conf) from
      Subtype.ext (eqRaw.trans (Field.attr_val _).symm),
      show desc = Field.desc (edit item) from Subtype.ext eqDesc] at reject
    exact False.elim (keep_flags reject)
  | red_spec_object_define_own_prop_4_not_reject _ _ ptr name prior desc bit _ _ next =>
    have args := (unwrap r792 code).2
    apply route_data (base := base) (t := t) heap valid next
    change op {} "spec_object_define_own_prop_5" [ptr.val,name.val,prior.val,desc.val,bit.val] = _
    rw [node_eq r793 (node_inputs code),args]

theorem skip_or_write (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_define_own_prop_3" [addr.val,units word,
      .fields (edit item),t,.attr (.data base true enum conf),x]) :
    out = F.out_ter_2 (edited heap valid base item enum conf) F.true_0 := by
  cases at_spec_object_define_own_prop_3 run code (quiet rfl) with
  | red_spec_object_define_own_prop_3_undef_false =>
    have missing := (six (unwrap r791 code).2).2.2.2.2.1
    rw [Script.Global.missing_node] at missing
    cases missing
  | red_spec_object_define_own_prop_3_undef_true =>
    have missing := (six (unwrap r791 code).2).2.2.2.2.1
    rw [Script.Global.missing_node] at missing
    cases missing
  | red_spec_object_define_own_prop_3_includes _ _ _ _ prior desc _ _ covered =>
    obtain ⟨_,_,eqDesc,_,eqRaw,_⟩ := six (unwrap r791 code).2
    rw [Field.raw_value (v := prior) eqRaw,
      show desc = Field.desc (edit item) from Subtype.ext eqDesc] at covered
    rw [edited,ite_eq_left (contains.mp covered)]
  | red_spec_object_define_own_prop_3_not_include _ _ ptr name prior desc bit _ _ diff next =>
    obtain ⟨eqPtr,eqName,eqDesc,eqBit,eqRaw,_⟩ := six (unwrap r791 code).2
    have same := Field.raw_value (v := prior) eqRaw
    rw [same,show desc = Field.desc (edit item) from Subtype.ext eqDesc] at diff
    rw [edited,ite_eq_right (mt contains.mpr diff)]
    apply flags_unchanged (base := base) (t := t) heap valid next
    have ok := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at ok
    change op {} "spec_object_define_own_prop_4" [ptr.val,name.val,prior.val,desc.val,bit.val] = _
    rw [eqPtr,eqName,same,Field.attr_val,eqDesc,eqBit]
    exact node_eq r792 (Catch.five_ok heap.pointer (text_clean _)
      (by simp [T.ok]) (by simp [T.ok]) (eqBit ▸ ok.2.2.2.1))

theorem commit (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (base item : Objects.Value) (enum conf : Bool)
    (ext : E .t_bool) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_define_own_prop_3_6 addr (HeapReplay.key valid) (Field.desc (edit item))
        b (F.full_descriptor_some_1 (Field.attr (.data base true enum conf))) ext)
      (F.out_ter_2 (edited heap valid base item enum conf) F.true_0)) := by
  unfold edited
  split
  next h =>
    exact .red_spec_object_define_own_prop_3_includes _ _ _ _ _ _ _ _ (contains.mpr h)
  next h =>
    refine .red_spec_object_define_own_prop_3_not_include _ _ _ _ _ _ _ _ _
      (mt contains.mp h) ?_
    refine .red_spec_object_define_own_prop_4_not_reject _ _ _ _ _ _ _ _ keep_flags ?_
    refine .red_spec_object_define_own_prop_5_b st cx addr (HeapReplay.key valid)
      (Field.data base true enum conf) (Field.desc (edit item)) b _ (is_data item) ?_
    refine .red_spec_object_define_own_prop_6b_false_accept _ _ _ _ _ _ _ _ may_write ?_
    refine .red_spec_object_define_own_prop_write st _ cx addr (HeapReplay.key valid)
      (Field.attr (.data base true enum conf)) _ b _ merge.symm ?_
    exact (heap.set_iff valid _ _).mpr rfl

end JsProof.JSCert.Typed.Invariant.Property
