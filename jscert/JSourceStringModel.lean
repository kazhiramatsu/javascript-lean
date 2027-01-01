import JSourceStringBoundary
import Test262StringExotic

/-! Pair the final JSCert string judgment with the descriptor that
Test262's StringExotic profile actually probes. The UTF-16 path permits
unpaired surrogates. Only widened byte strings get a Coq projection. -/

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

/-- Payloads corresponding to SourceStringRule.observation. -/
inductive ByteIndex.Observation where
  | missing
  | immutable (bytes : Bytes)
  | other

def ByteIndex.projected (b : Bytes) (i : Int) : ByteIndex.Observation :=
  if (b.length : Int) ≤ i then .missing else .immutable ((b.drop i.natAbs).take 1)

/-- Flags matter. The rejected shape has no representation here. -/
def ByteIndex.Observation.means : ByteIndex.Observation → Option Descriptor → Prop
  | .missing, d => d = none
  | .immutable b, d => d = some (.data (.primitive (.text (widen b))) false true false)
  | .other, _ => False

theorem ByteIndex.projection (b : Bytes) (i : Int) :
    (ByteIndex.projected b i).means (ByteIndex.source b i) := by
  rw [ByteIndex.source,ByteIndex.projected]
  split
  · exact rfl
  · rw [sourceSub,sourceSlice_spec]
    exact rfl

/-- A string command uses its proven length and index, with no
out-of-band values for a missing descriptor. -/
def ByteIndex.query (s : Text) (ok : Text.Valid s) (i : Nat) : E (.request .t_full_descriptor) :=
  F.spec_string_get_own_prop_6_3 ⟨units s,.utf16 s ok⟩
    ⟨.z i,.integer _⟩ ⟨.z s.length,.integer _⟩

/-- No claim about the earlier ToInt32 and string formatting steps.
The caller supplies the successfully resolved canonical decimal key. -/
structure ByteIndex.Corresponds (s : Text) (i : Nat) (d : Option Descriptor) : Prop where
  small : i < 2147483648
  valid : Text.Valid s
  indexed : StringIndex.property s (Assign.indexKey i) = d
  bytes : ∀ b : Bytes, widen b = s → (ByteIndex.projected b i).means d
  reference : ∀ (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx),
    st.val.ok = true → ∃ out : E (.reply .t_full_descriptor),
      Typed.Derives cfg (.spec st cx (ByteIndex.query s valid i) out) ∧
      out.val = .node "specret_val" [st.val,readDescriptor d]
  run : ∀ (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx),
    st.val.ok = true → ∀ out : E (.reply .t_full_descriptor),
      Execution.Derives cfg (.spec st cx (ByteIndex.query s valid i) out) ↔
        out.val = .node "specret_val" [st.val,readDescriptor d]

theorem ByteIndex.replay {s : Text} {i : Nat} {d : Option Descriptor} (valid : Text.Valid s)
    (small : i < 2147483648) (result : StringIndex.property s (Assign.indexKey i) = d) :
    ByteIndex.Corresponds s i d := by
  have answer := (ByteIndex.standard s (i := i) (by unfold Arrays.maxLength; omega)).trans result
  have window : 0 ≤ (i : Int) ∧ (i : Int) < 2147483648 := by omega
  let x : E .t_string := ⟨units s,.utf16 s valid⟩
  let k : E .t_int := ⟨.z i,.integer _⟩
  let n : E .t_int := ⟨.z s.length,.integer _⟩
  refine ⟨small,valid,result,?_,?_,?_⟩
  · rintro b rfl
    have h := ByteIndex.projection b i
    rwa [ByteIndex.agrees b small,result] at h
  · intro cfg st cx safe
    obtain ⟨out,old,eq⟩ := ByteIndex.historical (s := x) (k := k) (n := n)
      (u := s) (i := i) cfg cx safe rfl rfl rfl
    rw [ByteIndex.reply,answer] at eq
    exact ⟨out,old,eq⟩
  · intro cfg st cx safe out
    have h := ByteIndex.execution_iff (s := x) (k := k) (n := n) (u := s)
      (i := i) cfg cx safe rfl rfl rfl out
    rw [and_iff_right window,ByteIndex.reply,answer] at h
    exact h

theorem ByteIndex.Corresponds.realized {s : Text} {i : Nat} {d : Option Descriptor}
    (h : ByteIndex.Corresponds s i d) (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (safe : st.val.ok = true) :
    ∃ out : E (.reply .t_full_descriptor),
      Typed.Derives cfg (.spec st cx (ByteIndex.query s h.valid i) out) ∧
      Execution.Derives cfg (.spec st cx (ByteIndex.query s h.valid i) out) ∧
      out.val = .node "specret_val" [st.val,readDescriptor d] := by
  obtain ⟨out,old,eq⟩ := h.reference cfg st cx safe
  exact ⟨out,old,(h.run cfg st cx safe out).mpr eq,eq⟩

theorem ByteIndex.probed {s : Text} {name : Text} {u : Nat}
    (made : Created s) (seen : Probed s name u) :
    ∃ i, Key.string name = Assign.indexKey i ∧ i < s.length ∧
      (i < 2147483648 → ByteIndex.Corresponds s i (some (StringIndex.data u))) := by
  obtain ⟨i,h,eq,key⟩ := seen.inRange
  refine ⟨i,eq,h,fun small => ByteIndex.replay made.valid small ?_⟩
  rw [indexUnit s (Nat.lt_of_lt_of_le h made.size) h,key]

theorem ByteIndex.window_probe {s : Text} {i : Nat} (made : Created s)
    (small : i < 2147483648) (hit : i < s.length) :
    ByteIndex.Corresponds s i (some (StringIndex.data s[i])) ∧
    Probed s ((Nat.toDigits 10 i).map Char.toNat) s[i] := by
  have result := indexUnit s (Nat.lt_of_lt_of_le hit made.size) hit
  exact ⟨ByteIndex.replay made.valid small result,probe made result⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.projection
#print axioms JsProof.JSCert.Source.ByteIndex.replay
#print axioms JsProof.JSCert.Source.ByteIndex.Corresponds.realized
#print axioms JsProof.JSCert.Source.ByteIndex.probed
#print axioms JsProof.JSCert.Source.ByteIndex.window_probe
