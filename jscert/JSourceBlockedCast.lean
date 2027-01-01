import JSourceBlockedConversions

/-! The state is unchanged across both calls to ToInt32 and the
intervening ToString. These conclusions are forced by the rules and
use no conversion assumptions on the input key. -/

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

variable {q : E (.request .t_int)} {r : E (.reply .t_int)}

theorem Forced.to_signed (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_to_int32_1" [normalOut st.val (num (fromText word))]) :
    r.val = answer st.val (.z (StringReplay.signed word)) := by
  cases at_spec_to_int32_1 run code (Forced.no_abort (v := .primitive (.number (fromText word)))
      (s := st.val) rfl) with
  | red_spec_to_int32_1 _ t _ u =>
    obtain ⟨state,n⟩ := Forced.outputNumber (st := t) (u := u)
      (n := fromText word) (singleton (unwrap r887 code).2)
    change op {} "ret" [t.val,op {} "JsNumber.to_int32" [u.val]] = _
    rw [state,n,compute_eq (v := .z (StringReplay.signed word)) r63
      (single_ok (by simp [num,T.ok])) rfl]
    exact compute_eq r486 (both_ok safe (by simp [T.ok])) rfl

theorem Forced.cast (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_to_int32" [units word]) :
    r.val = answer st.val (.z (StringReplay.signed word)) := by
  cases at_spec_to_int32 run code (quiet rfl) with
  | red_spec_to_int32 _ _ v o _ number next =>
    have key : v.val = units word := singleton (unwrap r886 code).2
    have out := Forced.to_number (word := word) safe number (by
      change op {} "spec_to_number" [v.val] = _
      rw [key]
      exact node_eq r891 (single_ok (text_clean _)))
    apply Forced.to_signed (word := word) safe next
    change op {} "spec_to_int32_1" [o.val] = _
    rw [out]
    exact node_eq r887 (single_ok (by simp [normalOut,done,result,atom,emptyLab,
      Concrete.asVal,T.ok,safe,num]))

theorem Forced.signed_key {key : E .t_string}
    (safe : st.val.ok = true) (hk : key.val = units word)
    (run : Execution.Derives cfg (.spec st cx (F.spec_to_int32_1 key) r)) :
    r.val = answer st.val (.z (StringReplay.signed word)) := by
  apply Forced.cast safe run
  change op {} "spec_to_int32" [op {} "value_prim" [op {} "prim_string" [key.val]]] = _
  have p : Payload (units word) := payload_literal (.text _)
  rw [hk,p.prim_string,p.value_prim]
  exact node_eq r886 (single_ok (text_clean _))

def Forced.rewritten (word : Text) : Text := ByteIndex.digits (StringReplay.signed word).natAbs

theorem Forced.spelling {i : E .t_int} {o : E .t_out}
    (safe : st.val.ok = true) (hi : i.val = .z (StringReplay.signed word))
    (run : Execution.Derives cfg (.expr st cx (F.spec_to_string_1 (F.abs_1 i)) o)) :
    o.val = normalOut st.val (units (Forced.rewritten word)) := by
  let u := (StringReplay.signed word).natAbs
  have small : u < 10^10 := Nat.lt_of_le_of_lt (NumberInput.absolute _) (by decide)
  apply Forced.to_string safe run _ (NumberInput.written small)
  change op {} "spec_to_string" [op {} "value_prim" [op {} "prim_number"
    [op {} "JsNumber.of_int" [op {} "abs" [i.val]]]]] = _
  have p : Payload (num (.ofNat u)) := payload_literal (.number _)
  rw [hi,compute_eq (v := .z u) r80 (single_ok (by simp [T.ok])) rfl,
    compute_eq (v := num (.ofNat u)) r62 (single_ok (by simp [T.ok])) rfl,
    p.prim_number,p.value_prim]
  exact node_eq r898 (single_ok (by simp [num,T.ok]))

theorem Forced.spelling_iff :
    Forced.rewritten word = word ↔ StringReplay.different word = false := by
  rw [StringReplay.different,StringReplay.adjusted_eq,Bool.not_eq_false']
  change _ ↔ (units word == StringReplay.printed word) = true
  rw [T.beq_iff,NumberInput.reprint]
  exact ⟨fun h => congrArg units h.symm,
    fun h => Datum.text.inj (Value.primitive.inj (T.val.inj h.symm))⟩
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Forced.to_signed
#print axioms JsProof.JSCert.Source.Forced.cast
#print axioms JsProof.JSCert.Source.Forced.signed_key
#print axioms JsProof.JSCert.Source.Forced.spelling
#print axioms JsProof.JSCert.Source.Forced.spelling_iff
