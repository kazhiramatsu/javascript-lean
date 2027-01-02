import FlowClassStringExoticField

/-! Every own property of the initial wrapper is immutable, whether
    it is a materialized code unit or the length. A confirmed fresh write
    can therefore never be mistaken for the untouched initial wrapper. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExotic.ExoticFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.OrdinaryAccess (get set)
open Flow.NoAccessors (forbid)
open BoxedBrand (Receiver Family State World initial freshId boxing)
open Values (Text Datum Number)
open PrimitiveHome (key)

theorem no_fresh {s} (made : Created s) (k : Key) (v : Objects.Value) :
    (Receiver.string s).node.own k ≠ some (.fresh v) := by
  rw [made.exotic,StringIndex.own]
  let len := Descriptor.data (.primitive (.number (.ofNat s.length))) false false false
  have base : (StringIndex.base (some Family.string.proto) s).own k =
      (if k = Assign.lengthKey then some len else none) := rfl
  rw [base]
  by_cases key : k = Assign.lengthKey
  · rw [ite_eq_left key]
    dsimp only [len,Descriptor.fresh]
    intro no
    cases no
  rw [ite_eq_right key]
  intro no
  obtain ⟨_,_,impossible⟩ := StringIndex.code_unit (k := k) (d := .fresh v)
    made.valid made.size no
  cases impossible

theorem original_iff {p : Setup} (made : Created p.text) (wrote : p.Stored) :
    p.after = heap p.text ↔ p.write.isNone = true := by
  constructor
  · intro eq
    rw [Setup.Stored,eq] at wrote
    cases w : p.write with
    | none => rfl
    | some pair =>
      obtain ⟨name,d⟩ := pair
      rw [w] at wrote
      obtain ⟨_,_,_,o,node,own⟩ := wrote
      cases Option.some.inj (node.symm.trans made.lookup)
      exact False.elim (no_fresh made _ _ own)
  intro clean
  rw [Setup.after,Option.isNone_iff_eq_none.mp clean]

theorem index_iff {s name u} (made : Created s) :
    probeUnit s name = some u ↔ Probed s name u := by
  constructor
  · intro unit
    rw [probeUnit] at unit
    cases hit : StringIndex.property s (.string name) with
    | none => rw [hit] at unit; cases unit
    | some d =>
      obtain ⟨_,_,rfl⟩ := StringIndex.code_unit made.valid made.size hit
      rw [hit] at unit
      cases unit
      exact probe made hit
  intro ok
  obtain ⟨i,lt,key,eq⟩ := ok.inRange
  have hit : StringIndex.property s (.string name) = some (StringIndex.data u) :=
    (StringIndex.property_iff made.size).mpr ⟨i,lt,key,congrArg StringIndex.data eq.symm⟩
  rw [probeUnit,hit]
  rfl

end JsProof.Test262.StringExotic.ExoticFlow
