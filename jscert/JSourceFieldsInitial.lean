import JSourceFieldsOrdinary
import JInitialProof

/-! Non-vacuity on the actual initial global. The property named NaN is
read from the ES5 store at object 21. The proposed replacement is the
second quiet NaN from JSourceBits.v. On the Coq side the interpretation
of JsNumber.nan as q0 is a choice, not an assumption about its extraction. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total

def Field.global : E .t_object_loc := ⟨loc 21,.objectId 21⟩
def Field.nanKey : E .t_string := asBytes [78,97,78]
def Field.key : List Nat := [78,97,78]
def Field.original := Descriptor.data (Field.numeric Bits.q0) false false false

def Field.checkGlobal : T → Bool
  | .obj o => decide (o.own (.string Field.key) = some Field.original)
  | _ => false

theorem Field.checked : Field.checkGlobal ((getObj initial (loc 21)).atN 0) = true := by
  decide +kernel

theorem Field.initial_value : F.state_initial_0.val = initial := by
  change op {} "state_initial" [] = _
  rw [routedCompute {} [] r983 rfl]
  rfl

theorem Field.found :
    ∃ o, (getObj F.state_initial_0.val Field.global.val).atN 0 = .obj o ∧
      o.own (.string Field.key) = some Field.original := by
  rw [Field.initial_value]
  have check := Field.checked
  change ∃ o, (getObj initial (loc 21)).atN 0 = .obj o ∧ _
  cases h : (getObj initial (loc 21)).atN 0 <;> rw [h] at check <;>
    simp only [Field.checkGlobal,Bool.false_eq_true,decide_eq_true_eq] at check
  all_goals first | contradiction | exact ⟨_,rfl,check⟩

def Field.command := Field.request Field.global Field.nanKey Field.original
  (Field.patch Bits.q1) F.false_0 F.true_0

theorem Field.global_application (cfg : Input) (c : E .t_execution_ctx) :
    let s := F.state_initial_0
    holds (F.object_property_4 s Field.global Field.nanKey (F.Some_1 (Field.attr Field.original))) ∧
    (∃ o, (getObj s.val Field.global.val).atN 0 = .obj o ∧
       define o (.string Field.key) (Field.patch Bits.q1) = some o) ∧
    (∀ out, Execution.Derives cfg (.expr s c Field.command out) ↔ out = F.out_ter_2 s F.true_0) ∧
    ¬Execution.Derives cfg (.expr s c Field.command (F.out_ter_2 s F.false_0)) := by
  obtain ⟨o,lookup,old⟩ := Field.found
  have clean : F.state_initial_0.val.ok = true := by rw [Field.initial_value]; exact initial_ok
  have locOK : Field.global.val.ok = true := by simp [Field.global,loc,T.ok]
  have keyOK : Field.nanKey.val = units Field.key := rfl
  have failOK : F.false_0.val.ok = true := by change no.ok = true; simp [no,flag,T.ok]
  have extOK : F.true_0.val.ok = true := by change yes.ok = true; simp [yes,flag,T.ok]
  have inc := (Field.contains_iff Bits.q0 Bits.q1 false false false).mpr (.inr Bits.payloads.2.2.2)
  rw [Field.includes_iff] at inc
  obtain ⟨guard,update,out⟩ := Field.observe cfg c clean locOK keyOK failOK extOK lookup old inc
  exact ⟨guard,⟨o,lookup,update⟩,out,fun h => Field.separate _ clean ((out _).mp h).symm⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Field.checked
#print axioms JsProof.JSCert.Source.Field.initial_value
#print axioms JsProof.JSCert.Source.Field.found
#print axioms JsProof.JSCert.Source.Field.global_application
