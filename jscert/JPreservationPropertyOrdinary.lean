import JPreservationPropertyFrame

/-!
Executable-rule characterization for ordinary [[Put]] on an existing
writable data field. These are the concrete methods reached on this
path. A receiver may be non-extensible, and the field may be
non-enumerable and non-configurable.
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


structure Ordinary (obj : Objects.Object) (c m : T) : Prop where
  lookup : slot (record obj c m) "object_get_own_prop_" = atom "builtin_get_own_prop_default"
  can : slot (record obj c m) "object_can_put_" = atom "builtin_can_put_default"
  put : slot (record obj c m) "object_put_" = atom "builtin_put_default"
  define : slot (record obj c m) "object_define_own_prop_" = atom "builtin_define_own_prop_default"

theorem Ordinary.methods (h : Ordinary obj c m) (heap : HeapReplay.Ready st addr obj c m) :
    Methods st addr := by
  constructor <;> rw [heap.found]
  · exact h.can
  · exact h.put

theorem Ordinary.present (h : Ordinary obj c m) (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (state : StateOK st.val)
    (found : obj.own (.string word) = some (.data base w enum conf)) :
    Present st addr (HeapReplay.key valid) (.data base w enum conf) := by
  refine ⟨state,word,rfl,heap.pointer,⟨obj,?_,found⟩,?_⟩
  · rw [heap.found]; rfl
  · rw [heap.found]; exact h.lookup

theorem Ordinary.observe (h : Ordinary obj c m) (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (state : StateOK st.val)
    (found : obj.own (.string word) = some (.data base true enum conf))
    (clean : b.val.ok = true) (eq : val.val = .val item) (live : Value st.val (.val item)) :
    Response cfg st cx (.node "spec_object_put" [addr.val,units word,val.val,b.val])
      (normalOut (edited heap valid base item enum conf).val emptyRV) :=
  let prior := h.present heap valid state found
  (assigned heap valid clean prior h.define eq live).put prior (h.methods heap)

theorem Ordinary.data_iff (h : Ordinary obj c m) (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (state : StateOK st.val)
    (found : obj.own (.string word) = some (.data base true enum conf))
    (clean : b.val.ok = true) (eq : val.val = .val item) (live : Value st.val (.val item))
    (cfg : Input) (cx : Ctx) :
    let final := edited heap valid base item enum conf
    Frame st final addr word ∧
    readOwn final.val addr.val (.string word) = some (.data item true enum conf) ∧
    (final = st ↔ base = item) ∧
    ∀ out, Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 addr (HeapReplay.key valid) val b) out) ↔
      out.val = normalOut final.val emptyRV :=
  ⟨edit_frame heap valid state live,edit_read heap valid found,
    changed_iff heap valid found,fun _ =>
      put_iff heap valid clean (h.present heap valid state found) h.define (h.methods heap) eq live⟩

end JsProof.JSCert.Typed.Invariant.Property
