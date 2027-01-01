import JSourceReplayWrite

/-! A fresh field on an extensible string wrapper. Prove the complete
DefineOwnProperty rule in both models from a missing own descriptor.
The caller must supply the original Test262 Set for JS assignment. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Total.Heap

variable {s : E .t_state} {l : E .t_object_loc} {o : Object} {c m : T}
  {name : Text}

def HeapReplay.fields (d : Descriptor) : E .t_descriptor :=
  ⟨.fields (Fields.full d),.fields _⟩

theorem HeapReplay.data (v : Objects.Value) :
    let f := HeapReplay.fields (.fresh v)
    HeapReplay.attribute (.fresh v) =
      choose (α := E .t_attributes)
        (holds (F.descriptor_is_generic_1 f) ∨ holds (F.descriptor_is_data_1 f))
        (F.attributes_data_of_descriptor_1 f) (F.attributes_accessor_of_descriptor_1 f) := by
  intro f
  have positive : holds (F.descriptor_is_data_1 f) := by
    change op {} "descriptor_is_data" [.fields (Fields.full (.fresh v))] = yes
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [choose,ite_eq_left (.inr positive)]
  apply Subtype.ext
  have convert : (F.attributes_data_of_descriptor_1 f).val = .attr (.fresh v) := by
    change op {} "attributes_data_of_descriptor" [.fields (Fields.full (.fresh v))] = _
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  change _ = op {} "attributes_data_of" [(F.attributes_data_of_descriptor_1 f).val]
  rw [convert]
  simp only [op,T.ok,List.all_cons,List.all_nil]
  rfl

theorem HeapReplay.Ready.extensible (r : HeapReplay.Ready s l o c m)
    (openObj : o.extensible = true) : holds (F.object_extensible_3 s l F.true_0) := by
  change op {} "object_extensible" [s.val,l.val,yes] = yes
  have step : compute {} "object_extensible" [s.val,l.val,yes] =
      some (flag (slot (getObj s.val l.val) "object_extensible_" == yes)) := by rfl
  rw [HeapReplay.holds_iff r337 step,r.found,T.beq_iff]
  refine ⟨by simp [r.state,r.pointer,yes,flag,T.ok],?_⟩
  exact congrArg flag openObj

def StringReplay.Definition (s : E .t_state) (l : E .t_object_loc)
    (name : Text) (v : Objects.Value) (t : E .t_state) : Prop :=
  ∀ (cfg : Input) (cx : E .t_execution_ctx) (strict : E .t_bool),
    ∃ key : E .t_string, key.val = units name ∧
      let code := F.spec_object_define_own_prop_4 l key (HeapReplay.fields (.fresh v)) strict
      let expr := Judgment.expr s cx code (F.out_ter_2 t F.true_0)
      Typed.Derives cfg expr ∧ Execution.Derives cfg expr

theorem HeapReplay.Ready.define (r : HeapReplay.Ready s l o c m)
    (openObj : o.extensible = true)
    (ordinary : slot (record o c m) "object_define_own_prop_" = atom "builtin_define_own_prop_default")
    (valid : Text.Valid name) (absent : StringReplay.LookupAt s l name none) (v : Objects.Value) :
    StringReplay.Definition s l name v (r.put valid (.fresh v)) := by
  let key := HeapReplay.key valid
  let desc := HeapReplay.fields (.fresh v)
  let attr := HeapReplay.attribute (.fresh v)
  let post := r.put valid (.fresh v)
  intro cfg cx strict
  obtain ⟨k,out,word,old,new,missing⟩ := absent cfg cx
  have eq : k = key := Subtype.ext word
  have reply : out = F.ret_2 s F.full_descriptor_undef_0 := by
    apply Subtype.ext
    rw [missing]
    change _ = op {} "ret" [s.val,atom "full_descriptor_undef"]
    simp only [op,r.state,atom,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq,reply] at old new
  have dispatch : holds (F.object_method_4 F.object_define_own_prop__0 s l
      F.builtin_define_own_prop_default_0) := r.method rfl rfl ordinary
  have ok := r.extensible openObj
  have write := (r.set_iff valid (.fresh v) post).mpr rfl
  refine ⟨key,rfl,?_,?_⟩
  · exact Typed.Derives.red_spec_object_define_own_prop s cx l key desc strict _ _ dispatch
      (Typed.Derives.red_spec_object_define_own_prop_1_default s cx l key desc strict _ _ old
        (Typed.Derives.red_spec_object_define_own_prop_2 s s cx l key desc strict _ _ _ ok
          (Typed.Derives.red_spec_object_define_own_prop_3_undef_true s cx l key desc strict attr post
            (HeapReplay.data v) write)))
  · exact Execution.Derives.red_spec_object_define_own_prop s cx l key desc strict _ _ dispatch
      (Execution.Derives.red_spec_object_define_own_prop_1_default s cx l key desc strict _ _ new
        (Execution.Derives.red_spec_object_define_own_prop_2 s s cx l key desc strict _ _ _ ok
          (Execution.Derives.red_spec_object_define_own_prop_3_undef_true s cx l key desc strict attr post
            (HeapReplay.data v) write)))

theorem StringReplay.define {u : Text} (ok : Text.Valid u) (valid : Text.Valid name)
    (absent : StringReplay.Lookup u name none) (v : Objects.Value) :
    StringReplay.Definition (ByteIndex.state u ok) (ByteIndex.location u ok) name v
      (StringReplay.written ok valid (.fresh v)) :=
  (StringReplay.ready u ok).define rfl rfl valid absent.paired v


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.HeapReplay.data
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.extensible
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.define
#print axioms JsProof.JSCert.Source.StringReplay.define
