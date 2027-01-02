import JSourceArgumentsAllocate
import JSourceBoxLength

/-! Arguments length is measured from the actual list and converted through the original Number operators. -/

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

def ArgObject.size (count : Nat) : Descriptor :=
  .data (.primitive (.number (Values.Number.ofNat count))) true false true

def ArgObject.measured (args : E (.seq .t_value)) : E .t_attributes :=
  F.attributes_data_intro_4 (F.JsNumber_of_int_1 (F.length_1 args)) F.true_0 F.false_0 F.true_0

theorem ArgObject.measure (ok : args.val.ok = true) :
    ArgObject.measured args = Field.attr (ArgObject.size args.val.args.length) := by
  have raw : (F.length_1 args).val = .z args.val.args.length :=
    compute_eq r305 (single_ok ok) rfl
  have number : (F.JsNumber_of_int_1 (F.length_1 args)).val =
      num (Values.Number.ofNat args.val.args.length) := by
    change op {} "JsNumber.of_int" [(F.length_1 args).val] = _
    rw [raw]
    exact compute_eq r62 (single_ok (by simp [T.ok])) rfl
  have p : Payload (num (Values.Number.ofNat args.val.args.length)) :=
    payload_literal (.number _)
  apply Subtype.ext
  rw [Field.attr_val]
  change op {} "attributes_data_of" [op {} "attributes_data_intro"
    [op {} "value_prim" [op {} "prim_number"
      [(F.JsNumber_of_int_1 (F.length_1 args)).val]],F.true_0.val,F.false_0.val,F.true_0.val]] = _
  rw [number,p.prim_number,p.value_prim,true_bit,false_bit,
    compute_eq (v:=.attr (ArgObject.size args.val.args.length)) r97
      (Catch.four_ok p.1 yes_clean (show no.ok = true from Branch.boolean_clean false) yes_clean) rfl]
  exact compute_eq r100 (single_ok (by simp [T.ok])) rfl

theorem ArgObject.size_spec (ok : args.val.ok = true) :
    (F.spec_object_define_own_prop_4 (pointer n) F.lit27 (ArgObject.measured args) F.false_0).val =
      ArgObject.define n StringBox.name (ArgObject.size args.val.args.length) := by
  apply ArgObject.request rfl (congrArg Subtype.val StringBox.literal)
  rw [ArgObject.measure ok]
  exact Field.as_full _

def ArgObject.sized (count : Nat) :=
  ArgObject.blank.put (.string StringBox.name) (ArgObject.size count)

def ArgObject.Begin.withSize (h : ArgObject.Begin st.val n) (count : Nat) :=
  h.layout.heap.put StringBox.name_valid (ArgObject.size count)

theorem ArgObject.Begin.length (h : ArgObject.Begin st.val n) (count : Nat) :
    let after := h.withSize count
    ArgObject.Layout after n (ArgObject.sized count) ∧
      Immutable.Keeps st after ∧
      Response cfg h.store cx (ArgObject.define n StringBox.name (ArgObject.size count))
        (normalOut after.val yes) := by
  have ok : LiveDescriptor h.store.val (ArgObject.size count) := trivial
  obtain ⟨next,keep⟩ := h.layout.stored StringBox.name_valid ok
  exact ⟨next,h.keeps.trans keep,h.layout.write StringBox.name_valid ok rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.measure
#print axioms JsProof.JSCert.Source.ArgObject.size_spec
#print axioms JsProof.JSCert.Source.ArgObject.Begin.length
