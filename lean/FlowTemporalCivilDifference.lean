import FlowTemporalCivilWindow

/-!
The forward rule uses a candidate month and checks both bounds.
Conversely, on a valid destination every witness of the declarative
quantity forces that exact candidate. No assertion literal chooses
the sign, count, unit or final balance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a b : Civil} {d e : Date} {y z : Int} {m n : Nat}

variable {mode : Mode} {unit : Options.Measure} {src dest : Payload}
  {since hours : Bool} {d : Duration} {amount : Int} {shape : Form}

theorem quantity_iff (valid : dest.valid = true) :
    quantify mode unit src dest = some amount ↔ Quantity mode unit src dest amount := by
  refine ⟨quantified,?_⟩
  intro hit
  cases hit with
  | constant plain scale x y chosen =>
    rw [quantify,plain,scale,x,y,← (signed_iff (positive scale)).mpr chosen]
    rfl
  | irregular width start stop chosen =>
    rw [quantify,width,start,stop]
    exact (relative_iff (source_good valid stop)).mpr chosen

theorem display_iff :
    display shape amount = some d ↔ Display shape amount d := by
  refine ⟨displayed,?_⟩
  intro h
  obtain ⟨rfl,valid,recover⟩ := h
  rw [display]
  dsimp only
  rw [valid,decide_eq_true recover]
  rfl

theorem difference_iff (valid : dest.valid = true) :
    difference since hours mode unit src dest = some d ↔
    DifferenceResult since hours mode unit src dest d := by
  refine ⟨differs,?_⟩
  intro hit
  obtain ⟨_,_,chosen,q,showResult⟩ := hit.result
  rw [difference,chosen,quantity,(quantity_iff valid).mpr q]
  exact display_iff.mpr showResult

end JsProof.Test262.TemporalCivilOrder
