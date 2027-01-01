import JSourceStringModelPass

/-! Synthetic source examples. The same script is bound to both Test262
modes. Large signed indices, changes to data attributes, shadowing and
isolated surrogates are checked independently. -/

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

open JsProof.Test262 (script)
open JsProof.Test262.DataViewNumericScan (lexCut)

/-- A fixed lexical cut is only a proposal. Both pieces, the helper
selection and the list of arithmetic operands are checked. -/
def ByteIndex.checkCut (helpers : Bool) (powers : List (Nat × Nat)) (a b : String) : Option Bool :=
  match lexCut a b (a ++ b) with
  | .ok ts =>
    match JsProof.Test262.StringExotic.parse ts with
    | some p => some (decide (operands p = powers) && check helpers p)
    | none => none
  | _ => none

theorem ByteIndex.from_cut {helpers : Bool} {powers : List (Nat × Nat)} (a b : String)
    (ok : ByteIndex.checkCut helpers powers a b = some true) :
    ∀ strict, ByteIndex.Bound helpers powers strict (script strict (a ++ b)) := by
  rw [ByteIndex.checkCut] at ok
  split at ok
  next ts lex =>
    split at ok
    next p parsed =>
      obtain ⟨used,checked⟩ := (Bool.and_eq_true ..).mp (Option.some.inj ok)
      exact (ByteIndex.certificate_iff helpers powers _).mp
        (pass_cut (header := "") (by rw [String.empty_append]) rfl lex parsed
          (of_decide_eq_true used) checked)
    next => contradiction
  next => contradiction

def ByteIndex.box := "var v=new String('ab');"

theorem ByteIndex.unit_and_absence :
    ∀ strict, ByteIndex.Bound false [] strict (script strict
      (ByteIndex.box ++ "\nassert.sameValue(v['0'],'a');assert.sameValue(v['2'],undefined);")) :=
  ByteIndex.from_cut _ _ (by decide +kernel)

theorem ByteIndex.verify_unit :
    ∀ strict, ByteIndex.Bound true [] strict (script strict
      (ByteIndex.box ++ "\nverifyProperty(v,'1',{enumerable:true,writable:false,configurable:false});")) :=
  ByteIndex.from_cut _ _ (by decide +kernel)

theorem ByteIndex.power_unit :
    ∀ strict, ByteIndex.Bound false [(2,1)] strict (script strict
      (ByteIndex.box ++ "\nassert.sameValue(v[Math.pow(2,1)-1],'b');")) :=
  ByteIndex.from_cut _ _ (by decide +kernel)

theorem ByteIndex.ordinary_shadow :
    ∀ strict, ByteIndex.Bound false [] strict (script strict
      (ByteIndex.box ++ "\nv['2']='x';assert.sameValue(v[2],'x');assert.sameValue(v[0],'a');")) :=
  ByteIndex.from_cut _ _ (by decide +kernel)

theorem ByteIndex.surrogate :
    ∀ strict, ByteIndex.Bound false [] strict (script strict
      ("var v=String('\\uD83D');" ++ "\nassert.sameValue(v[0],'\\uD83D');")) :=
  ByteIndex.from_cut _ _ (by decide +kernel)

theorem ByteIndex.test262_boundary :
    ∀ strict, ByteIndex.Bound false [] strict (script strict
      (ByteIndex.box ++ "\nassert.sameValue(v['2147483648'],undefined);")) :=
  ByteIndex.from_cut _ _ (by decide +kernel)

theorem ByteIndex.wrong_legacy :
    ByteIndex.checkCut false [] ByteIndex.box "\nassert.sameValue(v['2147483648'],'a');" = some false :=
  by decide +kernel

theorem ByteIndex.wrong_original :
    ByteIndex.checkCut false [] ByteIndex.box "\nassert.sameValue(v['2147483648'],'');" = some false :=
  by decide +kernel

theorem ByteIndex.wrong_flags :
    ByteIndex.checkCut true [] ByteIndex.box
      "\nverifyProperty(v,'1',{enumerable:true,writable:true,configurable:false});" = some false :=
  by decide +kernel

theorem ByteIndex.wrong_operands :
    ByteIndex.checkCut false [] ByteIndex.box
      "\nassert.sameValue(v[Math.pow(2,1)-1],'b');" = some false :=
  by decide +kernel

theorem ByteIndex.cut_guard :
    ByteIndex.checkCut false [] ByteIndex.box "assert.sameValue(v['0'],'a');" = none :=
  by decide +kernel

theorem ByteIndex.signed_zero :
    ∀ strict, ByteIndex.Bound false [] strict (script strict
      (ByteIndex.box ++ "\nassert.sameValue(v[-0],'a');assert.sameValue(v['-0'],undefined);")) :=
  ByteIndex.from_cut _ _ (by decide +kernel)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.from_cut
#print axioms JsProof.JSCert.Source.ByteIndex.unit_and_absence
#print axioms JsProof.JSCert.Source.ByteIndex.verify_unit
#print axioms JsProof.JSCert.Source.ByteIndex.power_unit
#print axioms JsProof.JSCert.Source.ByteIndex.ordinary_shadow
#print axioms JsProof.JSCert.Source.ByteIndex.surrogate
#print axioms JsProof.JSCert.Source.ByteIndex.test262_boundary
#print axioms JsProof.JSCert.Source.ByteIndex.wrong_legacy
#print axioms JsProof.JSCert.Source.ByteIndex.wrong_original
#print axioms JsProof.JSCert.Source.ByteIndex.wrong_flags
#print axioms JsProof.JSCert.Source.ByteIndex.wrong_operands
#print axioms JsProof.JSCert.Source.ByteIndex.cut_guard
#print axioms JsProof.JSCert.Source.ByteIndex.signed_zero
