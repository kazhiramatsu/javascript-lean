import JSourceStringBoundary

/-! For a canonical key, make both numerical conversion obligations
explicit. These predicates talk only about the actual arithmetic,
without assuming any of the lookup or conversion judgments. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore


open Values
set_option exponentiation.threshold 4096

def ByteIndex.digits (i : Nat) := (Nat.toDigits 10 i).map Char.toNat

def ByteIndex.Arithmetic (i : Nat) : Prop :=
  signed32 (truncated (fromText (ByteIndex.digits i))) = (i : Int) ∧
  text (numberString (.ofNat i)) = units (ByteIndex.digits i)

def ByteIndex.integer (i : Nat) : E .t_int := ⟨.z i,.integer _⟩

def ByteIndex.spelling (i : Nat) : E .t_string :=
  F.convert_prim_to_string_1 (F.abs_1 (ByteIndex.integer i))

theorem ByteIndex.formatted (i : Nat) :
    (ByteIndex.spelling i).val = text (numberString (.ofNat i)) := by
  have value : (F.JsNumber_of_int_1 (F.abs_1 (ByteIndex.integer i))).val = num (.ofNat i) := by
    change op {} "JsNumber.of_int" [op {} "abs" [.z i]] = _
    have a : op {} "abs" [.z i] = .z i := by
      simp only [op,T.ok,List.all_cons,List.all_nil]
      rfl
    rw [a]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  change op {} "convert_prim_to_string"
    [op {} "prim_number" [(F.JsNumber_of_int_1 (F.abs_1 (ByteIndex.integer i))).val]] = _
  have p : Payload (num (.ofNat i)) := payload_literal (.number _)
  rw [value,p.prim_number]
  simp only [op,num,T.ok,List.all_cons,List.all_nil]
  rfl

theorem ByteIndex.key {i : Nat} (ok : ByteIndex.Arithmetic i) :
    (ByteIndex.spelling i).val = units (ByteIndex.digits i) :=
  (ByteIndex.formatted i).trans ok.2

theorem ByteIndex.parsed {i : Nat} (ok : ByteIndex.Arithmetic i) :
    F.JsNumber_to_int32_1 (F.convert_prim_to_number_1 (ByteIndex.spelling i)) =
      ByteIndex.integer i := by
  apply Subtype.ext
  change op {} "JsNumber.to_int32"
    [op {} "convert_prim_to_number" [op {} "prim_string" [(ByteIndex.spelling i).val]]] = _
  have p : Payload (units (ByteIndex.digits i)) := payload_literal (.text _)
  rw [ByteIndex.key ok,p.prim_string]
  have val : op {} "convert_prim_to_number" [units (ByteIndex.digits i)] =
      num (fromText (ByteIndex.digits i)) := by
    simp only [op,units,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [val]
  change _ = T.z i
  rw [← ok.1] -- Keep the digits on the left as the input.
  simp only [op,num,T.ok,List.all_cons,List.all_nil]
  rfl

theorem ByteIndex.small {i : Nat} (ok : ByteIndex.Arithmetic i) :
    i < 2147483648 := by
  have signed := ok.1
  have upper := Int.emod_lt_of_pos
    (truncated (fromText (ByteIndex.digits i)) + 2147483648)
    (by decide : (0 : Int) < 4294967296)
  unfold signed32 at signed
  omega

theorem ByteIndex.convert {i : Nat} (ok : ByteIndex.Arithmetic i) (cfg : Input)
    (st : E .t_state) (cx : E .t_execution_ctx) :
    let key := ByteIndex.spelling i
    let k := ByteIndex.integer i
    let left := Judgment.spec st cx (F.spec_to_int32_1 key) (F.ret_2 st k)
    let right := Judgment.expr st cx (F.spec_to_string_1 (F.abs_1 k)) (F.out_ter_2 st key)
    (Typed.Derives cfg left ∧ Typed.Derives cfg right) ∧
    (Execution.Derives cfg left ∧ Execution.Derives cfg right) := by
  intro key k left right
  refine ⟨⟨?_,Typed.Derives.red_spec_to_string_prim st cx _ _ rfl⟩,
    ⟨?_,Execution.Derives.red_spec_to_string_prim st cx _ _ rfl⟩⟩
  · unfold left k
    rw [← ByteIndex.parsed ok]
    exact Typed.Derives.red_spec_to_int32 st cx _ _ _
      (Typed.Derives.red_spec_to_number_prim st cx _ _ rfl)
      (Typed.Derives.red_spec_to_int32_1 st st cx _)
  · unfold left k
    rw [← ByteIndex.parsed ok]
    exact Execution.Derives.red_spec_to_int32 st cx _ _ _
      (Execution.Derives.red_spec_to_number_prim st cx _ _ rfl)
      (Execution.Derives.red_spec_to_int32_1 st st cx _)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.formatted
#print axioms JsProof.JSCert.Source.ByteIndex.key
#print axioms JsProof.JSCert.Source.ByteIndex.parsed
#print axioms JsProof.JSCert.Source.ByteIndex.small
#print axioms JsProof.JSCert.Source.ByteIndex.convert
