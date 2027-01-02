import JSourceArgumentsDescend
import JSourceIndexCast

/-! Use the proved decimal conversion for argument keys, keeping the raw formatting condition explicit. -/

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

open Script.Global (eight)
variable {i j count : Nat} {cursor : E .t_int} {aliases : E (.seq .t_string)}
  {aType : Ty} {seq : E (.seq aType)} {element : E aType}

variable {mapPtr : E .t_object_loc} {sub : E (.seq .t_string)}
  {given : E (.seq .t_value)} {chain : E (.seq .t_env_loc)}

def ArgObject.Formats (count : Nat) : Prop :=
  ∀ i, i < count → text (numberString (.ofNat i)) = units (ByteIndex.digits i)

theorem ArgObject.decimal (small : count ≤ 10^10) : ArgObject.Formats count :=
  fun _ lower => NumberInput.written (Nat.lt_of_lt_of_le lower small)

theorem ArgObject.distinct_keys (ne : i ≠ j) :
    Objects.Key.string (ByteIndex.digits i) ≠ .string (ByteIndex.digits j) := by
  intro eq
  exact ne (NumberInput.injective.mp (congrArg units (Objects.Key.string.inj eq)))

theorem ArgObject.nondigit {head : Nat} {tail : List Nat} (bound : 57 < head) (i : Nat) :
    Objects.Key.string (head::tail) ≠ .string (ByteIndex.digits i) := by
  intro eq
  have hit : head ∈ ByteIndex.digits i := (Objects.Key.string.inj eq) ▸ List.Mem.head tail
  exact Nat.not_le_of_gt bound (NumberInput.digit hit).2

theorem ArgObject.index_key (pos : cursor.val = .z i)
    (written : text (numberString (.ofNat i)) = units (ByteIndex.digits i)) :
    (F.convert_prim_to_string_1 cursor).val = units (ByteIndex.digits i) := by
  have eq : cursor = F.abs_1 (ByteIndex.integer i) := by
    apply Subtype.ext
    rw [pos]
    change _ = op {} "abs" [.z i]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact (ByteIndex.formatted i).trans written

theorem ArgObject.item_fields (payload : value.val = .val v) :
    F.descriptor_of_attributes_1 (F.attributes_data_intro_all_true_1 value) =
      HeapReplay.fields (.fresh v) := by
  have data : F.attributes_data_intro_all_true_1 value = Field.data v true true true := by
    apply Subtype.ext
    change op {} "attributes_data_intro_all_true" [value.val] = _
    rw [payload]
    exact compute_eq r98 (single_ok (by simp [T.ok])) rfl
  rw [data]
  exact Field.as_full (.fresh v)

theorem ArgObject.index_request (pos : cursor.val = .z i) (payload : value.val = .val v)
    (p : ptr.val = ArgObject.addr n)
    (written : text (numberString (.ofNat i)) = units (ByteIndex.digits i)) :
    (F.spec_object_define_own_prop_4 ptr (F.convert_prim_to_string_1 cursor)
      (F.attributes_data_intro_all_true_1 value) F.false_0).val =
        ArgObject.define n (ByteIndex.digits i) (.fresh v) :=
  ArgObject.request p (ArgObject.index_key pos written) (ArgObject.item_fields payload)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.decimal
#print axioms JsProof.JSCert.Source.ArgObject.distinct_keys
#print axioms JsProof.JSCert.Source.ArgObject.nondigit
#print axioms JsProof.JSCert.Source.ArgObject.index_key
#print axioms JsProof.JSCert.Source.ArgObject.item_fields
#print axioms JsProof.JSCert.Source.ArgObject.index_request
