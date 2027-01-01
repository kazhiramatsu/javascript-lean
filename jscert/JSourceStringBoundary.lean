import JSourceStringRun

/-! Agreement on the proven range, and a concrete failure of the
unrestricted source-to-standard and reference-to-source claims.
The rejected conclusion here concerns the last lookup judgment. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore


variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {s : E .t_string} {k n : E .t_int}

/-- Both executable and historical Lean results exist on the safe range.
For every execution derivation the result is exact. The source byte
semantics and the indexed-property model agree on the descriptor. -/
theorem ByteIndex.valid (cfg : Input) (cx : E .t_execution_ctx)
    (b : Bytes) (j : Nat) (small : j < 2147483648)
    (safe : st.val.ok = true) (hs : s.val = units (widen b)) (hk : k.val = .z j)
    (hn : n.val = .z (widen b).length) :
    (∃ out : E (.reply .t_full_descriptor),
      Typed.Derives cfg (.spec st cx (F.spec_string_get_own_prop_6_3 s k n) out) ∧
      out.val = .node "specret_val" [st.val,readDescriptor (ByteIndex.source b j)] ∧
      Execution.Derives cfg (.spec st cx (F.spec_string_get_own_prop_6_3 s k n) out)) ∧
    (∀ out : E (.reply .t_full_descriptor),
      Execution.Derives cfg (.spec st cx (F.spec_string_get_own_prop_6_3 s k n) out) ↔
      out.val = .node "specret_val" [st.val,
        readDescriptor (StringIndex.property (widen b) (Assign.indexKey j))]) := by
  have window : 0 ≤ (j : Int) ∧ (j : Int) < 2147483648 := by omega
  obtain ⟨out,old,eq⟩ := ByteIndex.historical cfg cx safe hs hk hn
  refine ⟨⟨out,old,?_,(ByteIndex.execution_iff cfg cx safe hs hk hn out).mpr ⟨window,eq⟩⟩,?_⟩
  · rw [ByteIndex.nonnegative _ window.1]
    exact eq
  · intro other
    rw [ByteIndex.execution_iff cfg cx safe hs hk hn, and_iff_right window,
      ByteIndex.reply, ← ByteIndex.nonnegative _ window.1, ByteIndex.agrees b small]

/-- A negative index cannot be rescued by choosing a different output
or another rule. -/
theorem ByteIndex.blocked (cfg : Input) (cx : E .t_execution_ctx)
    {i : Int} {u : List Nat} (negative : i < 0) (safe : st.val.ok = true)
    (hs : s.val = units u) (hk : k.val = .z i) (hn : n.val = .z u.length)
    (out : E (.reply .t_full_descriptor)) :
    ¬ Execution.Derives cfg (.spec st cx (F.spec_string_get_own_prop_6_3 s k n) out) :=
  fun h => (Int.not_le_of_gt negative) ((ByteIndex.execution_iff cfg cx safe hs hk hn out).mp h).1.1

/-- Concrete Lean counterparts of the number assumptions in
JSourceString.v. Conversion uses the actual operations. -/
theorem ByteIndex.parse_signed :
    (F.JsNumber_to_int32_1 (F.convert_prim_to_number_1 boundaryKey)).val =
      .z (-2147483648) := by
  rw [boundaryNumber,boundaryInt]
  rfl

theorem ByteIndex.format_magnitude :
    (F.convert_prim_to_string_1 (F.abs_1 wrappedIndex)).val = text "2147483648" := by
  rw [boundaryString,keySpelling.1]

/-- Both conversion subderivations are still possible after adding
the index guard. Their outputs are unchanged. -/
theorem ByteIndex.conversion (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx) :
    Execution.Derives cfg (.spec st cx (F.spec_to_int32_1 boundaryKey) (F.ret_2 st wrappedIndex)) ∧
    Execution.Derives cfg (.expr st cx (F.spec_to_string_1 (F.abs_1 wrappedIndex))
      (F.out_ter_2 st boundaryKey)) := by
  constructor
  · rw [← boundaryInt]
    exact Execution.Derives.red_spec_to_int32 st cx _ _ _
      (Execution.Derives.red_spec_to_number_prim st cx _ _ boundaryNumber.symm)
      (Execution.Derives.red_spec_to_int32_1 st st cx _)
  · exact Execution.Derives.red_spec_to_string_prim st cx _ _ boundaryString.symm

theorem ByteIndex.sample :
    ByteIndex.source [97,98] (-2147483648) =
      some (.data (.primitive (.text [])) false true false) ∧
    ByteIndex.reference [97,98] (-2147483648) = some (StringIndex.data 97) ∧
    StringIndex.property [97,98] (.string decimalUnits) = none :=
  ⟨ByteIndex.source_outside _ (by decide) (by decide),
    ByteIndex.first _ _ (by decide), noCharacter⟩

/-- The original Lean judgment really returns the first character on
the allocated box. The source observation differs, the standard
property is absent, and the execution judgment rejects this final
index, including every alternative output. -/
theorem ByteIndex.counterexample (cfg : Input) (cx : E .t_execution_ctx) :
    Typed.Derives cfg (.spec sampleHeap cx (F.spec_object_get_own_prop_2 sampleLocation boundaryKey)
      (F.ret_2 sampleHeap wrongCharacter)) ∧
    (F.ret_2 sampleHeap wrongCharacter).val =
      .node "specret_val" [sampleHeap.val,.attr (StringIndex.data 97)] ∧
    wrongCharacter.val ≠ readDescriptor (ByteIndex.source [97,98] (-2147483648)) ∧
    ByteIndex.source [97,98] (-2147483648) ≠ StringIndex.property [97,98] (.string decimalUnits) ∧
    (∀ out : E (.reply .t_full_descriptor),
      ¬ Execution.Derives cfg (.spec sampleHeap cx (F.spec_string_get_own_prop_6_3
        sampleText wrappedIndex ⟨.z 2,.integer _⟩) out)) := by
  have old := referenceCounterexample cfg cx
  refine ⟨old.1,old.2.1,?_,?_,?_⟩
  · rw [referenceCharacter,ByteIndex.sample.1]
    nofun
  · rw [ByteIndex.sample.1,ByteIndex.sample.2.2]
    nofun
  · exact ByteIndex.blocked cfg cx (i := -2147483648) (u := [97,98])
      (by decide) sampleSafe rfl rfl rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.valid
#print axioms JsProof.JSCert.Source.ByteIndex.blocked
#print axioms JsProof.JSCert.Source.ByteIndex.parse_signed
#print axioms JsProof.JSCert.Source.ByteIndex.format_magnitude
#print axioms JsProof.JSCert.Source.ByteIndex.conversion
#print axioms JsProof.JSCert.Source.ByteIndex.sample
#print axioms JsProof.JSCert.Source.ByteIndex.counterexample
