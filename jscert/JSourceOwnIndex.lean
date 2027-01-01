import JSourceOwnTable

/-! An independent, executable index recognizer for strings of length
    at most 2^32-1. Reuse the port's ToUint32 and ToString semantics
    and require an exact UTF-16 round trip. Overflow, a sign, padding,
    and imprecise parsing of very long inputs cannot introduce a hit.
    The Test262 scanner occurs only on the comparison side. -/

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


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

set_option exponentiation.threshold 4096

def StringOwn.cast (key : E .t_string) : E .t_int :=
  F.JsNumber_to_uint32_1 (F.convert_prim_to_number_1 key)

def StringOwn.reprint (key : E .t_string) : E .t_string :=
  F.convert_prim_to_string_1 (F.abs_1 (StringOwn.cast key))

def StringOwn.Casts (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (key : E .t_string) : Prop :=
  Execution.Derives cfg (.spec st cx (F.spec_to_uint32_1 key)
    (F.ret_2 st (StringOwn.cast key))) ∧
  Execution.Derives cfg (.expr st cx (F.spec_to_string_1 (F.abs_1 (StringOwn.cast key)))
    (F.out_ter_2 st (StringOwn.reprint key)))

theorem StringOwn.casts (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (key : E .t_string) : StringOwn.Casts cfg st cx key :=
  ⟨Execution.Derives.red_spec_to_uint32 st cx _ _ _
      (Execution.Derives.red_spec_to_number_prim st cx _ _ rfl)
      (Execution.Derives.red_spec_to_uint32_1 st st cx _),
    Execution.Derives.red_spec_to_string_prim st cx _ _ rfl⟩

def StringOwn.index (key : E .t_string) : Option Nat :=
  match (StringOwn.cast key).val with
  | .z z => if 0 ≤ z ∧ z.toNat < Arrays.maxLength ∧
               (key.val == (StringOwn.reprint key).val) = true then some z.toNat else none
  | _ => none

def StringOwn.candidate (word : Text) :=
  (truncated (fromText word) % 4294967296).toNat

variable {k : E .t_string}

theorem StringOwn.unsigned (h : k.val = units word) :
    StringOwn.cast k = ByteIndex.integer (StringOwn.candidate word) := by
  apply Subtype.ext
  change op {} "JsNumber.to_uint32"
    [op {} "convert_prim_to_number" [op {} "prim_string" [k.val]]] =
      .z (StringOwn.candidate word)
  have p : Payload (units word) := payload_literal (.text _)
  have n : op {} "convert_prim_to_number" [units word] = num (fromText word) :=
    compute_eq (xs := [units word]) r152 (single_ok (text_clean _)) rfl
  rw [h,p.prim_string,n,StringOwn.candidate,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact compute_eq (xs := [num (fromText word)]) r65
    (single_ok (by simp [num,T.ok])) rfl

theorem StringOwn.printed (h : k.val = units word) :
    (StringOwn.reprint k).val = units (ByteIndex.digits (StringOwn.candidate word)) := by
  unfold StringOwn.reprint
  rw [StringOwn.unsigned h]
  have hi := Int.emod_lt_of_pos (truncated (fromText word)) (show (0 : Int) < 4294967296 by decide)
  have small : StringOwn.candidate word < 10^10 := by unfold StringOwn.candidate; omega
  exact (ByteIndex.formatted _).trans (NumberInput.written small)

theorem StringOwn.exact {i : Nat} (small : i < Arrays.maxLength) :
    StringOwn.candidate (ByteIndex.digits i) = i := by
  unfold Arrays.maxLength at small
  have safe : i ≤ 2^53 := by omega
  rw [StringOwn.candidate,NumberInput.read safe,truncated,Number.natural_exact safe]
  change (Int.ofNat (i * 2^1074 / 2^1074) % 4294967296).toNat = i
  rw [Nat.mul_div_cancel i (Nat.pow_pos (by decide)),
    Int.ofNat_eq_natCast,Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

theorem StringOwn.index_iff (h : k.val = units word) {i : Nat} :
    StringOwn.index k = some i ↔ i < Arrays.maxLength ∧ word = ByteIndex.digits i := by
  rw [StringOwn.index,StringOwn.unsigned h]
  change (if 0 ≤ (StringOwn.candidate word : Int) ∧
    (Int.ofNat (StringOwn.candidate word)).toNat < Arrays.maxLength ∧
    (k.val == (StringOwn.reprint k).val) = true then some (StringOwn.candidate word) else none) =
    some i ↔ _
  rw [StringOwn.printed h,h]
  constructor
  · split
    next ok =>
      intro hit
      obtain rfl := Option.some.inj hit
      exact ⟨ok.2.1,Datum.text.inj (Value.primitive.inj (T.val.inj ((T.beq_iff _ _).mp ok.2.2)))⟩
    next => intro hit; cases hit
  · rintro ⟨small,rfl⟩
    rw [StringOwn.exact small,ite_eq_left ⟨by omega,small,(T.beq_iff _ _).mpr rfl⟩]

theorem StringOwn.scanner (h : k.val = units word) :
    StringOwn.index k = StringIndex.index (.string word) := by
  apply Option.ext
  intro i
  rw [StringOwn.index_iff h,StringIndex.index_iff]
  exact and_congr_right fun _ => ⟨fun e => congrArg Key.string e, fun e => Key.string.inj e⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringOwn.casts
#print axioms JsProof.JSCert.Source.StringOwn.unsigned
#print axioms JsProof.JSCert.Source.StringOwn.printed
#print axioms JsProof.JSCert.Source.StringOwn.exact
#print axioms JsProof.JSCert.Source.StringOwn.index_iff
#print axioms JsProof.JSCert.Source.StringOwn.scanner
