import JSourceBoxProof

/-! Positive and negative controls for the comparison. -/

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


open JsProof.Test262
open TypedSetPrimitive (Memory)
variable {cfg : Input} {cx : E .t_execution_ctx}
  {str word : Text} {h t : Memory} {i : ObjectId} {o : Object} {out : Getter}

theorem StringBox.code_units (cfg : Input) (cx : E .t_execution_ctx) (h : Memory) :
    ∃ i t o, StringBox.Bridge cfg cx [55357,56832] h t i o ∧
      ∀ (call : Calls TypedSetPrimitive.State) (n : Nat),
        Get call t i Assign.lengthKey (.object i) (n+1)
          (.normal (.primitive (.number (Number.ofNat 2))),t) ∧
        Get call t i (Assign.indexKey 0) (.object i) (n+1)
          (.normal (.primitive (.text [55357])),t) ∧
        Get call t i (Assign.indexKey 1) (.object i) (n+1)
          (.normal (.primitive (.text [56832])),t) := by
  have made : Created [55357,56832] := JsProof.Test262.StringExotic.created (by decide)
  obtain ⟨i,t,o,step,box⟩ := StringBox.realize h made
  exact ⟨i,t,o,StringBox.bridge cfg cx step box,fun call n =>
    ⟨box.length call n,box.unit made.size call n (j := 0) (by decide),
      box.unit made.size call n (j := 1) (by decide)⟩⟩

theorem StringBox.bad_unit (cfg : Input) (cx : E .t_execution_ctx) (h : Memory) :
    ¬ ∃ i t o, StringBox.Bridge cfg cx [65536] h t i o := by
  intro run
  exact (Nat.lt_irrefl 65536) (((StringBox.complete cfg cx _ _).mp run).1 65536 (.head _))

theorem StringBox.bad_length (box : StringBox.Wrapper h str i t o)
    (cfg : Input) (cx : E .t_execution_ctx) :
    let valid := (StringBox.domain box).valid
    ¬ (∃ out, StringOwn.Derives cfg (StringBox.final valid) cx
        (StringBox.pointer valid) F.lit27 out ∧
      out.val = answer (StringBox.final valid).val
        (.attr (.data (.primitive (.number (Number.ofNat str.length))) true false false))) := by
  intro good
  rintro ⟨out,run,wrong⟩
  rw [StringBox.literal] at run
  have seen := (StringBox.observed box StringBox.name_valid).mp run
  rw [StringBox.modern box] at seen
  have eq := (pair_args (T.node.inj (seen.symm.trans wrong)).2).2
  change T.attr (StringBox.length str) = _ at eq
  cases eq

/-- The first dead end of the signed rules persists on this real
    wrapper. The replacement returns an explicit absent descriptor
    when the string is too short. -/
theorem StringBox.fix_boundary (box : StringBox.Wrapper h str i t o)
    (short : str.length ≤ 2147483648) (cfg : Input) (cx : E .t_execution_ctx) :
    let valid := (StringBox.domain box).valid
    (∀ out : Getter, ¬ Execution.Derives cfg (.spec (StringBox.final valid) cx
      (F.spec_object_get_own_prop_2 (StringBox.pointer valid) boundaryKey) out)) ∧
    (∃ out, StringOwn.Derives cfg (StringBox.final valid) cx (StringBox.pointer valid)
      boundaryKey out ∧ out.val = getter (StringBox.final valid).val) ∧
    o.own (.string decimalUnits) = none := by
  intro valid
  have made := StringBox.domain box
  have missing : StringIndex.own str (StringIndex.base (some 70) str) (.string decimalUnits) = none := by
    have no : (StringIndex.base (some 70) str).own (.string decimalUnits) = none := rfl
    rw [StringIndex.own,no]
    exact indexAbsent str (by decide) short
  refine ⟨StringBox.blocked valid made.size cfg cx,?_,(StringBox.modern box _).trans missing⟩
  exact (StringOwn.total (StringBox.layout valid made.size)
    (NumberInput.valid 2147483648) cfg cx none).mpr missing

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringBox.code_units
#print axioms JsProof.JSCert.Source.StringBox.bad_unit
#print axioms JsProof.JSCert.Source.StringBox.bad_length
#print axioms JsProof.JSCert.Source.StringBox.fix_boundary
