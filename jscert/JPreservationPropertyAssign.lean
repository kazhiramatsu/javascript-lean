import JPreservationPropertyDefine
import JSiteData

/-!
Ordinary assignment to an existing writable own data property, all
flags, values, strictness modes and extensibility settings. The state
is derived by the object storage guard and independently shown to
satisfy the heap invariant. The theorem makes no claim about accessors,
proxies, primitive receivers or absent properties.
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


theorem define_iff (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (clean : b.val.ok = true)
    (p : Present st addr (HeapReplay.key valid) (.data base true enum conf))
    (ordinary : slot (record obj c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default") :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_define_own_prop_4 addr (HeapReplay.key valid) (Field.desc (edit item)) b) out) ↔
    out = F.out_ter_2 (edited heap valid base item enum conf) F.true_0 := by
  constructor
  · intro run
    exact define_only heap valid clean p ordinary run
      (node_eq r788 (Catch.four_ok heap.pointer (text_clean _) (by simp [Field.desc,T.ok]) clean))
  · rintro rfl
    refine .red_spec_object_define_own_prop st cx addr _ _ _ F.builtin_define_own_prop_default_0 _
      (heap.method (node_eq (xs := []) r335 rfl) (node_eq (xs := []) r125 rfl) ordinary) ?_
    refine .red_spec_object_define_own_prop_1_default st cx _ _ _ _ _ _ p.reply ?_
    refine .red_spec_object_define_own_prop_2 st st cx addr _ _ b _
      (Branch.bit obj.extensible) _ ((extension heap).mpr rfl) ?_
    rw [← DataGet.repack]
    exact commit heap valid base item enum conf _

theorem preserved (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (state : StateOK st.val) (value : Value st.val (.val item)) :
    StateOK (edited heap valid base item enum conf).val ∧
      Later st.val (edited heap valid base item enum conf).val := by
  unfold edited
  split
  · exact ⟨state,.refl _⟩
  · exact state.put_data heap.found value word true enum conf

theorem assigned (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (clean : b.val.ok = true)
    (p : Present st addr (HeapReplay.key valid) (.data base true enum conf))
    (ordinary : slot (record obj c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (eq : val.val = .val item) (value : Value st.val (.val item)) :
    Update cfg st cx addr (HeapReplay.key valid) val b (edited heap valid base item enum conf) := by
  have ok := (preserved (base := base) (enum := enum) (conf := conf) heap valid p.state value).1
  refine ⟨ok,eq.symm ▸ value.clean,clean,?_⟩
  intro out
  rw [patch_eq eq,define_iff heap valid clean p ordinary]
  have hit : (F.out_ter_2 (edited heap valid base item enum conf) F.true_0).val =
      normalOut (edited heap valid base item enum conf).val yes :=
    bit_out (b := true) ok on
  exact ⟨fun same => same.symm ▸ hit,fun same => Subtype.ext (same.trans hit.symm)⟩

theorem put_iff (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (clean : b.val.ok = true)
    (p : Present st addr (HeapReplay.key valid) (.data base true enum conf))
    (ordinary : slot (record obj c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default") (slots : Methods st addr)
    (eq : val.val = .val item) (value : Value st.val (.val item)) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 addr (HeapReplay.key valid) val b) out) ↔
    out.val = normalOut (edited heap valid base item enum conf).val emptyRV := by
  have update := assigned (cfg := cfg) (cx := cx) heap valid clean p ordinary eq value
  exact (update.put p slots).iff
    (node_eq r844 (Catch.four_ok heap.pointer p.name update.item_ok clean))

end JsProof.JSCert.Typed.Invariant.Property
