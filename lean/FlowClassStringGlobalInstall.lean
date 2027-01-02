import FlowClassStringGlobalWrite

/-! A global initialized by a fresh function shadows the inherited Object.prototype method. Both declarations precede the initializer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGlobal.GlobalFlow
open Objects
open Objects.TopLevel
open Flow.Linear (machine fetch fetching insist insisting)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringOverride.OverrideFlow (allocate allocation_iff methods models)

def install (dest : Key) : Code ObjectId :=
  (bindVar name).bind fun _ =>
  (bindVar dest).bind fun _ =>
  allocate.bind fun ids =>
  insist (decide (ids.1 ≠ 37)) <|
    (assign name (.object ids.1)).bind fun _ => .done ids.1

def Ready (strict : Bool) (dest : Key) (i : ObjectId) (d : World) : Prop :=
  ∃ a b j c, Introduced strict start name a ∧ Introduced strict a dest b ∧
    StringOverride.Declared b i j c ∧ i ≠ 37 ∧ Placed strict c name (.object i) d

theorem install_iff {dest i d} (strict : Bool) :
    Flow.Runs machine (install dest) start i d ↔ Ready strict dest i d := by
  constructor
  · intro ran
    obtain ⟨_,a,first,rest⟩ := Flow.Runs.bind_iff.mp ran
    obtain ⟨_,b,second,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨⟨i,j⟩,c,made,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨fresh,writes⟩ := insisting.mp rest
    obtain ⟨_,_,wrote,done⟩ := Flow.Runs.bind_iff.mp writes
    cases done
    exact ⟨a,b,j,c,(introduce_iff strict).mp (bind_iff.mp first),
      (introduce_iff strict).mp (bind_iff.mp second),allocation_iff.mp made,
      of_decide_eq_true fresh,(assign_iff strict).mp wrote⟩
  rintro ⟨a,b,j,c,first,second,made,fresh,wrote⟩
  exact .bind (bind_iff.mpr ((introduce_iff strict).mpr first))
    (.bind (bind_iff.mpr ((introduce_iff strict).mpr second))
      (.bind (allocation_iff.mpr made) (insisting.mpr ⟨decide_eq_true fresh,
        .bind ((assign_iff strict).mpr wrote) .done⟩)))

theorem fresh_method {body strict i d}
    (hit : StringOverride.call (installed i body) d (.object i) ((Goal.script strict).thisValue 36) [] =
      some (.normal (.primitive (.text body)),d)) : i ≠ 37 := by
  rintro rfl
  cases (StringOverride.pristine _ d ((Goal.script strict).thisValue 36)).2.symm.trans hit

end JsProof.Test262.StringGlobal.GlobalFlow
