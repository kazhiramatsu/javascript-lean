import JSourceReplay

/-! Independent synthetic scripts. No official source text is included.
A true/false pair below separates ordinary Test262 acceptance from
the signed decimal conversion and observation-domain gate. -/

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

def StringReplay.runCut (helpers : Bool) (powers : List (Nat × Nat))
    (a b : String) : Option (Bool × Bool) :=
  match lexCut a b (a ++ b) with
  | .ok ts =>
    match JsProof.Test262.StringExotic.parse ts with
    | some p => some (decide (operands p = powers) && check helpers p, StringReplay.gate p)
    | none => none
  | _ => none

theorem StringReplay.from_cut {helpers : Bool} {powers : List (Nat × Nat)}
    {a b : String} (r : StringReplay.runCut helpers powers a b = some (true,true)) :
    ∀ mode, StringReplay.Pass helpers powers mode (script mode (a ++ b)) := by
  rw [StringReplay.runCut] at r
  split at r
  next ts tokens =>
    split at r
    next p parsed =>
      obtain ⟨good,scope⟩ := Prod.mk.inj (Option.some.inj r)
      obtain ⟨uses,works⟩ := (Bool.and_eq_true ..).mp good
      exact StringReplay.pass_cut (header := "") (by rw [String.empty_append])
        rfl tokens parsed (of_decide_eq_true uses) works scope
    next => contradiction
  next => contradiction

theorem StringReplay.mixed :
    ∀ mode, StringReplay.Pass false [] mode (script mode
      (ByteIndex.box ++ "\nv.foo=8;assert.sameValue(v.foo,8);assert.sameValue(v[0],'a');")) :=
  StringReplay.from_cut (by decide +kernel)

theorem StringReplay.shadow :
    ∀ mode, StringReplay.Pass false [] mode (script mode
      (ByteIndex.box ++ "\nv['2']='Z';assert.sameValue(v[2],'Z');assert.sameValue(v[11],undefined);")) :=
  StringReplay.from_cut (by decide +kernel)

theorem StringReplay.readonly :
    ∀ mode, StringReplay.Pass true [] mode (script mode
      (ByteIndex.box ++ "\nverifyProperty(v,'0',{writable:false,enumerable:true,configurable:false});")) :=
  StringReplay.from_cut (by decide +kernel)

theorem StringReplay.stray :
    ∀ mode, StringReplay.Pass false [] mode (script mode
      ("var v=String('\\uDE00');" ++ "\nassert.sameValue(v[0],'\\uDE00');")) :=
  StringReplay.from_cut (by decide +kernel)

theorem StringReplay.non_numeric :
    ∀ mode, StringReplay.Pass false [] mode (script mode
      (ByteIndex.box ++ "\nassert.sameValue(v[NaN],undefined);assert.sameValue(v[Infinity],undefined);")) :=
  StringReplay.from_cut (by decide +kernel)

theorem StringReplay.wrapping :
    ∀ mode, StringReplay.Pass false [(4,16)] mode (script mode
      (ByteIndex.box ++ "\nassert.sameValue(v[Math.pow(4,16)-1],undefined);assert.sameValue(v[-1],undefined);")) :=
  StringReplay.from_cut (by decide +kernel)

theorem StringReplay.not_empty : StringReplay.gate ⟨⟨true,[],none⟩,[]⟩ = false := rfl

theorem StringReplay.blocked :
    StringReplay.runCut false [] ByteIndex.box
      "\nassert.sameValue(v['2147483648'],undefined);" = some (true,false) := by decide +kernel

theorem StringReplay.bad_reply :
    StringReplay.runCut false [] ByteIndex.box
      "\nassert.sameValue(v[0],'z');" = some (false,true) := by decide +kernel

theorem StringReplay.bad_power :
    StringReplay.runCut false [] ByteIndex.box
      "\nassert.sameValue(v[Math.pow(2,1)-1],'b');" = some (false,true) := by decide +kernel


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.from_cut
#print axioms JsProof.JSCert.Source.StringReplay.mixed
#print axioms JsProof.JSCert.Source.StringReplay.shadow
#print axioms JsProof.JSCert.Source.StringReplay.readonly
#print axioms JsProof.JSCert.Source.StringReplay.stray
#print axioms JsProof.JSCert.Source.StringReplay.non_numeric
#print axioms JsProof.JSCert.Source.StringReplay.wrapping
#print axioms JsProof.JSCert.Source.StringReplay.not_empty
#print axioms JsProof.JSCert.Source.StringReplay.blocked
#print axioms JsProof.JSCert.Source.StringReplay.bad_reply
#print axioms JsProof.JSCert.Source.StringReplay.bad_power
