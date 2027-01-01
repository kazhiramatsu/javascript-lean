import JRestoreStringBoundary
import JRestoreStringRun

/-! Concrete decimal conversion inside the reference derivation, including
the intermediate typed casts on the argument to spec_to_string. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects
set_option exponentiation.threshold 4096

def boundaryKey : E .t_string :=
  ⟨units decimalUnits,.utf16 decimalUnits (by simp [decimalUnits])⟩

def boundaryValue : E .t_number :=
  ⟨num (.ofNat 2147483648),.number _⟩

def wrappedIndex : E .t_int := ⟨.z (-2147483648),.integer _⟩

theorem keySpelling :
    boundaryKey.val = text "2147483648" ∧
    Assign.indexKey 2147483648 = .string decimalUnits := by
  constructor
  · unfold boundaryKey text
    apply congrArg units
    decide +kernel
  · decide +kernel

theorem boundaryNumber :
    F.convert_prim_to_number_1 boundaryKey = boundaryValue := by
  apply Subtype.ext
  change op {} "convert_prim_to_number" [op {} "prim_string" [units decimalUnits]] = _
  have p : Payload (units decimalUnits) := payload_literal (.text _)
  rw [p.prim_string]
  have n : op {} "convert_prim_to_number" [units decimalUnits] = num (fromText decimalUnits) := by
    simp only [op,units,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [n,decimalValue]
  rfl

theorem boundaryInt : F.JsNumber_to_int32_1 boundaryValue = wrappedIndex := by
  apply Subtype.ext
  change op {} "JsNumber.to_int32" [num (.ofNat 2147483648)] = .z (-2147483648)
  rw [← decimalToInt]
  simp only [op,num,T.ok,List.all_cons,List.all_nil]
  rfl

theorem boundaryString :
    F.convert_prim_to_string_1 (F.abs_1 wrappedIndex) = boundaryKey := by
  apply Subtype.ext
  have n : (F.JsNumber_of_int_1 (F.abs_1 wrappedIndex)).val = num (.ofNat 2147483648) := by
    change op {} "JsNumber.of_int" [op {} "abs" [.z (-2147483648)]] = _
    have a : op {} "abs" [.z (-2147483648)] = .z 2147483648 := by
      simp only [op,T.ok,List.all_cons,List.all_nil]
      rfl
    rw [a]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  change op {} "convert_prim_to_string"
    [op {} "prim_number" [(F.JsNumber_of_int_1 (F.abs_1 wrappedIndex)).val]] = _
  have p : Payload (num (.ofNat 2147483648)) := payload_literal (.number _)
  rw [n,p.prim_number,keySpelling.1,← decimalText]
  simp only [op,num,T.ok,List.all_cons,List.all_nil]
  rfl

theorem wrappedConversion (cfg : Input) (s : E .t_state) (c : E .t_execution_ctx) :
    Typed.Derives cfg (.spec s c (F.spec_to_int32_1 boundaryKey) (F.ret_2 s wrappedIndex)) ∧
    Typed.Derives cfg (.expr s c (F.spec_to_string_1 (F.abs_1 wrappedIndex))
      (F.out_ter_2 s boundaryKey)) := by
  constructor
  · rw [← boundaryInt]
    exact Typed.Derives.red_spec_to_int32 s c _ _ _
      (Typed.Derives.red_spec_to_number_prim s c _ _ boundaryNumber.symm)
      (Typed.Derives.red_spec_to_int32_1 s s c _)
  · exact Typed.Derives.red_spec_to_string_prim s c _ _ boundaryString.symm

theorem guardExcludesBoundary (s n : T) :
    Execution.Guard.stringWindow s wrappedIndex.val n = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨u,i,_,idx,_⟩ := (windowIff _ _ _).mp h
  have bad : (-2147483648 : Int) = i := T.z.inj idx
  omega

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.keySpelling
#print axioms JsProof.JSCert.Restore.boundaryNumber
#print axioms JsProof.JSCert.Restore.boundaryInt
#print axioms JsProof.JSCert.Restore.boundaryString
#print axioms JsProof.JSCert.Restore.wrappedConversion
#print axioms JsProof.JSCert.Restore.guardExcludesBoundary
