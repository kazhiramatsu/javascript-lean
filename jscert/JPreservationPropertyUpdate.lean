import JPreservationPropertyCurrent
import JPreservationLocalPutResult

/-!
Declaration instantiation and assignment share the same root-object
frame. In particular an existing declaration does not reset the property,
and a successful SameValue write need not allocate a different state.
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

open Script.Global (at_spec_env_record_has_binding at_spec_env_record_has_binding_1)
open Local (Place Asked)
variable {provide bit : Bool}

open Script
open Script.Global (arguments spelling globalLoc globalEnv_clean OrdinaryHas Vacant ChainMiss)

theorem Table.introduce (h : Table st) (admitName : admits word = true)
    (name : Values.Text.Representable word)
    (missing : readOwn st.val root.val (.string word) = none) :
    ∃ next : St, Local.Prepare cfg st cx globalEnv (units word) true strict false next ∧
      Frame st next root word ∧ Current next word .undef := by
  obtain ⟨safe,_,base⟩ := admitted.mp admitName
  obtain ⟨o,c,m,heap,ordinary,extensible⟩ := h.heap
  have target := root_binding (st := st) h.state (k := units word) ⟨word,rfl,name⟩
  have install := target.install (cfg := cfg) (cx := cx) (strict := strict)
    heap name.1 (h.missing base missing) h.readable.has ordinary extensible
  have frame : Frame st (heap.put name.1 blank) root word :=
    .data heap name.1 h.state (item := .undef) (.primitive .undef)
  refine ⟨heap.put name.1 blank,install,frame,h.after frame safe,name,?_⟩
  unfold readOwn
  rw [(heap.afterPut name.1 blank).found]
  exact Objects.Object.own_put _ _ _

theorem Current.write (h : Current st word base) (safe : word ≠ arguments)
    (val : Value st.val (.val item)) :
    ∃ next : St, Local.Write cfg st cx (Local.reference globalEnv (units word) strict) (.val item) next ∧
      Frame st next root word ∧ Current next word item := by
  obtain ⟨o,c,m,heap,ordinary,found⟩ := h.layout
  have frame := edit_frame (base := base) (enum := true) (conf := true)
    heap h.name.1 h.table.state val
  exact ⟨_,⟨h.table.state,.reference (h.bound.place.valid strict),val,
    frame.state,frame.later,h.bound.write_data heap h.name.1 ordinary found strict val⟩,
    frame,h.table.after frame safe,h.name,edit_read heap h.name.1 found⟩

end JsProof.JSCert.Typed.Invariant.Property
