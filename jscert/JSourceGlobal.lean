import JSourceFieldsInitial

/-! Dispatch on the actual global object in the ES5 initial state. The
proof reads the method slots and extensibility, then checks the concrete
method guards used by the typed rules. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total

def Global.ordinary (obj : T) :=
  (slot obj "object_get_own_prop_" == atom "builtin_get_own_prop_default") &&
  (slot obj "object_define_own_prop_" == atom "builtin_define_own_prop_default") &&
  (slot obj "object_extensible_" == yes)

theorem Global.checked : Global.ordinary (getObj initial (loc 21)) = true := by
  decide +kernel

theorem Global.facts :
    let obj := getObj F.state_initial_0.val Field.global.val
    (slot obj "object_get_own_prop_" = atom "builtin_get_own_prop_default" ∧
     slot obj "object_define_own_prop_" = atom "builtin_define_own_prop_default") ∧
     slot obj "object_extensible_" = yes := by
  have h := Global.checked
  simp only [Global.ordinary,Bool.and_eq_true,T.beq_iff] at h
  rw [Field.initial_value]
  exact h

theorem Global.clean : F.state_initial_0.val.ok = true ∧ Field.global.val.ok = true := by
  rw [Field.initial_value]
  exact ⟨initial_ok,by simp [Field.global,loc,T.ok]⟩

theorem Global.method {a : Ty} {m : E (.slot a)} {v : E a} {k t : String}
    (hm : m.val = atom k) (ht : v.val = atom t)
    (lookup : slot (getObj F.state_initial_0.val Field.global.val) k = atom t) :
    holds (F.object_method_4 m F.state_initial_0 Field.global v) := by
  change op {} "object_method" [m.val,F.state_initial_0.val,Field.global.val,v.val] = yes
  obtain ⟨hs,hl⟩ := Global.clean
  rw [hm,ht,routedCompute {} [atom k,F.state_initial_0.val,Field.global.val,atom t] r349
    (by simp [atom,hs,hl,T.ok])]
  change flag (slot (getObj F.state_initial_0.val Field.global.val) k == atom t) = yes
  rw [yes,Bits.flag_eq,T.beq_iff,lookup]

theorem Global.getter : holds (F.object_method_4 F.object_get_own_prop__0
    F.state_initial_0 Field.global F.builtin_get_own_prop_default_0) :=
  Global.method (routedAtom {} r343) (routedAtom {} r132) Global.facts.1.1

theorem Global.setter : holds (F.object_method_4 F.object_define_own_prop__0
    F.state_initial_0 Field.global F.builtin_define_own_prop_default_0) :=
  Global.method (routedAtom {} r335) (routedAtom {} r125) Global.facts.1.2

theorem Global.extensible :
    holds (F.object_extensible_3 F.state_initial_0 Field.global F.true_0) := by
  change op {} "object_extensible" [F.state_initial_0.val,Field.global.val,yes] = yes
  obtain ⟨hs,hl⟩ := Global.clean
  rw [routedCompute {} [F.state_initial_0.val,Field.global.val,yes] r337
    (by simp [yes,flag,hs,hl,T.ok])]
  change flag (slot (getObj F.state_initial_0.val Field.global.val) "object_extensible_" == yes) = yes
  rw [Global.facts.2,yes,Bits.flag_eq,T.beq_iff]


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Global.checked
#print axioms JsProof.JSCert.Source.Global.facts
#print axioms JsProof.JSCert.Source.Global.clean
#print axioms JsProof.JSCert.Source.Global.method
#print axioms JsProof.JSCert.Source.Global.getter
#print axioms JsProof.JSCert.Source.Global.setter
#print axioms JsProof.JSCert.Source.Global.extensible
