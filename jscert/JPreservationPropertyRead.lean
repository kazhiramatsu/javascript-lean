import JPreservationPropertyOrdinary
import JSourceGetOnlyAccess

/-!
Reuse the source replay Get continuation for an ordinary object.
Only the own data entry is inspected on a hit; the prototype need not
be null. This lemma recovers the concrete reply. Its ES5 value sort
is checked separately by callers that use the result as a value.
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


structure Readable (st : St) (addr : E .t_object_loc) : Prop where
  get : slot (getObj st.val addr.val) "object_get_" = atom "builtin_get_default"
  lookup : slot (getObj st.val addr.val) "object_get_prop_" = atom "builtin_get_prop_default"
  has : Script.Global.OrdinaryHas st.val addr.val

theorem Present.known {d : Descriptor} (p : Present st addr key d)
    (slots : Readable st addr) (eq : key.val = units word) :
    UniqueGet.Known st addr.val word (some d) := by
  obtain ⟨name,hit,look⟩ := p.lookup
  have same : name = word := by
    have raw := hit.symm.trans eq
    cases raw
    rfl
  subst name
  exact ⟨p.state.clean,p.pointer,slots.get,slots.lookup,(by intro h; cases h),
    fun run code => own_known p.state look run code⟩

theorem Present.property {d : Descriptor} (p : Present st addr key d)
    (slots : Readable st addr) :
    Query cfg st cx .t_full_descriptor (.node "spec_object_get_prop" [addr.val,key.val])
      (answer st.val (.attr d)) := by
  constructor
  · refine ⟨F.spec_object_get_prop_2 addr key,DataGet.own st d,
      node_eq r835 (both_ok p.pointer p.name),StringOwn.emitted p.state.clean d,?_⟩
    apply Execution.Derives.red_spec_object_get_prop st cx addr key F.builtin_get_prop_default_0
    · exact has_method p.state p.pointer (node_eq (xs := []) r345 rfl)
        (node_eq (xs := []) r134 rfl) slots.lookup
    exact .red_spec_object_get_prop_1_default st cx addr key _ _ p.reply
      (.red_spec_object_get_prop_2_not_undef st st cx addr key (HeapReplay.attribute d))
  · intro term r run code
    obtain ⟨word,eq,_⟩ := p.lookup
    rw [eq] at code
    exact UniqueGet.property (p.known slots eq) run code

theorem Present.get (p : Present st addr key (.data base w enum conf))
    (slots : Readable st addr) :
    Response cfg st cx (.node "spec_object_get" [addr.val,key.val])
      (normalOut st.val (.val base)) := by
  constructor
  · refine ⟨F.spec_object_get_2 addr key,DataGet.result st base w enum conf,
      node_eq r828 (both_ok p.pointer p.name),DataGet.normal p.state.clean _ _ _ _,?_⟩
    apply Execution.Derives.red_spec_object_get st cx addr key F.builtin_get_default_0
    · exact has_method p.state p.pointer (node_eq (xs := []) r342 rfl)
        (node_eq (xs := []) r129 rfl) slots.get
    refine .red_spec_object_get_1_default st cx _ addr key (DataGet.own st (.data base w enum conf))
      _ ?_ (DataGet.finish p.state.clean (F.value_object_1 addr) base w enum conf cfg cx).execution
    exact ((p.property slots).iff (node_eq r835 (both_ok p.pointer p.name))).mpr
      (StringOwn.emitted p.state.clean _)
  · intro term o run code
    obtain ⟨word,eq,_⟩ := p.lookup
    rw [eq] at code
    exact UniqueGet.request (p.known slots eq) .data run code

end JsProof.JSCert.Typed.Invariant.Property
