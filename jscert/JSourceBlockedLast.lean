import JSourceBlockedCast

/-! From a successful execution, recover StringData, the repeated
signed index conversion, the length and the actual descriptor. -/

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

variable {q : GetRequest} {r : Getter}

structure Forced.Record (s ptr : T) (str word : Text) : Prop where
  safe : s.ok = true
  valid : ptr.ok = true
  method : slot (getObj s ptr) "object_get_own_prop_" = atom "builtin_get_own_prop_string"
  contents : slot (getObj s ptr) "object_prim_value_" = present (units str)
  miss : ∃ a, (getObj s ptr).atN 0 = .obj a ∧ a.own (.string word) = none

theorem Forced.record (str word : Text) :
    Forced.Record (ByteIndex.store str) (loc 65537) str word := by
  refine ⟨ByteIndex.clean _,by simp [loc,T.ok],?_,?_,?_⟩
  · rw [ByteIndex.bound]
    rfl
  · rw [ByteIndex.bound]
    rfl
  · rw [ByteIndex.bound]
    exact ⟨{},rfl,rfl⟩

def Forced.Result (s : T) (str word : Text) (out : T) : Prop :=
  if StringReplay.different word then out = getter s
  else (0 ≤ StringReplay.signed word ∧ StringReplay.signed word < 2147483648) ∧
    out = ByteIndex.reply s str (StringReplay.signed word)

theorem Forced.last (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_string_get_own_prop_5"
      [units str,answer st.val (.z (StringReplay.signed word))]) :
    (0 ≤ StringReplay.signed word ∧ StringReplay.signed word < 2147483648) ∧
    r.val = ByteIndex.reply st.val str (StringReplay.signed word) := by
  cases at_spec_string_get_own_prop_5 run code (quiet rfl) with
  | red_spec_object_get_own_prop_string_5 _ t _ s i len _ size next =>
    obtain ⟨raw,wrapped⟩ := pair_args (unwrap r861 code).2
    obtain ⟨state,index⟩ := Forced.returned (s := t.val) (x := i.val) wrapped
    have stEq : t = st := Subtype.ext state
    subst t
    subst len
    have length : (F.String_length_1 s).val = .z str.length := by
      change op {} "String.length" [s.val] = _
      rw [raw]
      exact compute_eq r72 (single_ok (text_clean _)) rfl
    exact (ByteIndex.execution_iff cfg cx safe raw index length r).mp next

theorem Forced.again (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_string_get_own_prop_4" [units word,units str]) :
    (0 ≤ StringReplay.signed word ∧ StringReplay.signed word < 2147483648) ∧
    r.val = ByteIndex.reply st.val str (StringReplay.signed word) := by
  cases at_spec_string_get_own_prop_4 run code (quiet rfl) with
  | red_spec_object_get_own_prop_string_4 _ _ key s out _ call next =>
    obtain ⟨raw,textEq⟩ := pair_args (unwrap r860 code).2
    have cast := Forced.signed_key (key := key) safe raw call
    apply Forced.last (word := word) safe next
    change op {} "spec_string_get_own_prop_5" [s.val,out.val] = _
    rw [textEq,cast]
    exact node_eq r861 (both_ok (text_clean _) (by simp [answer,T.ok,safe]))

theorem Forced.string_data {ptr : Ptr} {data : E .t_string}
    (slotEq : slot (getObj st.val ptr.val) "object_prim_value_" = present (units str))
    (guard : holds (F.object_prim_value_3 st ptr data)) :
    data.val = units str := by
  have same : present (op {} "value_prim" [op {} "prim_string" [data.val]]) =
      slot (getObj st.val ptr.val) "object_prim_value_" :=
    ((tested (xs := [st.val,ptr.val,op {} "value_prim" [op {} "prim_string" [data.val]]])
      r352 rfl).mp guard).2
  have raw := Forced.primitive (p := F.prim_string_1 data) (d := .text str)
    (singleton (T.node.inj (same.trans slotEq)).2)
  change op {} "prim_string" [data.val] = _ at raw
  have good := single_arg (show (op {} "prim_string" [data.val]).ok = true by
    rw [raw]; simp [T.ok])
  obtain ⟨u,h⟩ := Stored.typed data.property good
  rw [h,compute_eq (v := units u) r440 (single_ok (text_clean _)) rfl] at raw
  exact h.trans raw

theorem Forced.compare (box : Forced.Record st.val locn str word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_string_get_own_prop_3"
      [locn,units word,normalOut st.val (units (Forced.rewritten word))]) :
    Forced.Result st.val str word r.val := by
  cases at_spec_string_get_own_prop_3 run code
      (Forced.no_abort (s := st.val) (v := .primitive (.text (Forced.rewritten word))) rfl) with
  | red_spec_object_get_own_prop_string_3_different _ t _ _ x y ne =>
    obtain ⟨_,key,printed⟩ := triple (unwrap r859 code).2
    obtain ⟨state,raw⟩ := Forced.outputString (st := t) (u := y)
      (word := Forced.rewritten word) printed
    have change : StringReplay.different word = true := by
      cases val : StringReplay.different word with
      | true => rfl
      | false =>
        rw [Forced.spelling_iff.mpr val] at raw
        exact False.elim (ne (Subtype.ext (key.trans raw.symm)))
    rw [Forced.Result,ite_eq_left change]
    change op {} "ret" [t.val,F.full_descriptor_undef_0.val] = _
    rw [state,missing_node]
    exact compute_eq r486 (both_ok box.safe missing_clean) rfl
  | red_spec_object_get_own_prop_string_3_same _ t _ ptr s key _ guard next =>
    obtain ⟨address,input,printed⟩ := triple (unwrap r859 code).2
    obtain ⟨state,raw⟩ := Forced.outputString (st := t) (u := key)
      (word := Forced.rewritten word) printed
    have same := Datum.text.inj (Objects.Value.primitive.inj (T.val.inj (raw.symm.trans input)))
    have stEq : t = st := Subtype.ext state
    subst t
    have data := Forced.string_data (ptr := ptr) (data := s) (str := str)
      (by rw [address]; exact box.contents) guard
    rw [Forced.Result,Forced.spelling_iff.mp same,ite_eq_right (by decide)]
    apply Forced.again box.safe next
    change op {} "spec_string_get_own_prop_4" [key.val,s.val] = _
    rw [input,data]
    exact node_eq r860 (both_ok (text_clean _) (text_clean _))
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Forced.record
#print axioms JsProof.JSCert.Source.Forced.last
#print axioms JsProof.JSCert.Source.Forced.again
#print axioms JsProof.JSCert.Source.Forced.string_data
#print axioms JsProof.JSCert.Source.Forced.compare
