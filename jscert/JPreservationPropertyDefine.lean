import JPreservationPropertyRoute
import JSourceReplayWrite

/-!
A full [[DefineOwnProperty]] request at an ordinary receiver. Its
current descriptor and extensibility are read from the same heap.
Extensibility need not be true: updating an existing writable data
property does not add an own key.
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

open Script.Global (at_spec_object_define_own_prop at_spec_object_define_own_prop_1
  at_spec_object_define_own_prop_2)

theorem extension (heap : HeapReplay.Ready st addr obj c m) {ext : E .t_bool} :
    holds (F.object_extensible_3 st addr ext) ↔ ext.val = flag obj.extensible := by
  have step : compute {} "object_extensible" [st.val,addr.val,ext.val] =
      some (flag (slot (getObj st.val addr.val) "object_extensible_" == ext.val)) := by rfl
  change op {} "object_extensible" [st.val,addr.val,ext.val] = yes ↔ _
  rw [HeapReplay.holds_iff r337 step,heap.found,T.beq_iff]
  constructor
  · exact fun h => h.2.symm
  · intro h
    exact ⟨three_ok heap.state heap.pointer (h.symm ▸ Branch.boolean_clean _),h.symm⟩

theorem after_lookup (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (clean : b.val.ok = true)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_define_own_prop_2" [addr.val,units word,
      .fields (edit item),b.val,answer st.val (.attr (.data base true enum conf))]) :
    out = F.out_ter_2 (edited heap valid base item enum conf) F.true_0 := by
  cases at_spec_object_define_own_prop_2 run code (quiet rfl) with
  | red_spec_object_define_own_prop_2 _ first _ ptr name desc bit prior ext _ test next =>
    obtain ⟨eqPtr,eqName,eqDesc,eqBit,reply⟩ := Catch.quint (unwrap r790 code).2
    obtain ⟨eqState,eqRaw⟩ := read_answer reply
    have same : first = st := Subtype.ext eqState
    subst first
    have samePtr : ptr = addr := Subtype.ext eqPtr
    subst ptr
    apply skip_or_write (t := b.val) (x := flag obj.extensible) heap valid next
    change op {} "spec_object_define_own_prop_3"
      [addr.val,name.val,desc.val,bit.val,prior.val,ext.val] = _
    rw [eqName,eqDesc,eqBit,eqRaw,(extension heap).mp test]
    exact node_eq r791 (six_ok heap.pointer (text_clean _) (by simp [T.ok]) clean
      (by simp [T.ok]) (Branch.boolean_clean _))

theorem standard_define (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (clean : b.val.ok = true)
    (p : Present st addr (HeapReplay.key valid) (.data base true enum conf))
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_define_own_prop_1" [atom "builtin_define_own_prop_default",
      addr.val,units word,.fields (edit item),b.val]) :
    out = F.out_ter_2 (edited heap valid base item enum conf) F.true_0 := by
  cases at_spec_object_define_own_prop_1 run code (quiet rfl) with
  | red_spec_object_define_own_prop_1_default _ _ ptr name desc bit _ prior get child =>
    obtain ⟨_,eqPtr,eqName,eqDesc,eqBit⟩ := Catch.quint (unwrap r789 code).2
    have reply := p.own.force get (by
      change op {} "spec_object_get_own_prop" [ptr.val,name.val] = _
      rw [eqPtr,eqName]
      exact node_eq r832 (both_ok heap.pointer (text_clean _)))
    apply after_lookup heap valid clean child
    change op {} "spec_object_define_own_prop_2" [ptr.val,name.val,desc.val,bit.val,prior.val] = _
    rw [eqPtr,eqName,eqDesc,eqBit,reply]
    exact node_eq r790 (Catch.five_ok heap.pointer (text_clean _) (by simp [T.ok]) clean
      (result_ok p.state _))
  | red_spec_object_define_own_prop_array_1 =>
    have eq := (Catch.quint (unwrap r789 code).2).1
    exact False.elim ((by decide : ("builtin_define_own_prop_array" : String) ≠
      "builtin_define_own_prop_default") (unwrap r124 eq).1)
  | red_spec_object_define_own_prop_args_obj =>
    have eq := (Catch.quint (unwrap r789 code).2).1
    exact False.elim ((by decide : ("builtin_define_own_prop_args_obj" : String) ≠
      "builtin_define_own_prop_default") (unwrap r123 eq).1)

theorem define_only (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (clean : b.val.ok = true)
    (p : Present st addr (HeapReplay.key valid) (.data base true enum conf))
    (ordinary : slot (record obj c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_define_own_prop"
      [addr.val,units word,.fields (edit item),b.val]) :
    out = F.out_ter_2 (edited heap valid base item enum conf) F.true_0 := by
  cases at_spec_object_define_own_prop run code (quiet rfl) with
  | red_spec_object_define_own_prop _ _ ptr name desc bit impl _ probe next =>
    obtain ⟨eqPtr,eqName,eqDesc,eqBit⟩ := Catch.quad (unwrap r788 code).2
    have hit := ((method _ _ _ _).mp probe).2
    have tag : F.object_define_own_prop__0.val = atom "object_define_own_prop_" :=
      node_eq (xs := []) r335 rfl
    rw [eqPtr,tag,heap.found] at hit
    apply standard_define heap valid clean p next
    change op {} "spec_object_define_own_prop_1" [impl.val,ptr.val,name.val,desc.val,bit.val] = _
    rw [hit.trans ordinary,eqPtr,eqName,eqDesc,eqBit]
    exact node_eq r789 (Catch.five_ok (atom_clean _) heap.pointer
      (text_clean _) (by simp [T.ok]) clean)

end JsProof.JSCert.Typed.Invariant.Property
