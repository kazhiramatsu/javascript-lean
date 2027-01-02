import FlowClassStringPatternPairEntry

/-! Recover the checker's concrete result, including its input size and
    character guards. The corresponding Received judgment omits these
    additional restrictions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternPair.PairFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (World operations)
open StringScripts.StringFlow (Code V basic basic_effect body body_effect operand operand_effect)
open StringPattern (initial)
open StringPattern.PatternFlow (receiver receiver_iff convert convert_iff)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open Values (Text Datum)

theorem converted_exact {h v s t} (ok : StringPattern.Converted h v s t) :
    Strings.toText operations h v = some (.normal s,t) := Strings.coerce_iff.mpr ok

theorem make_exact {s mode v h} (ok : StringPattern.Made s mode v h) :
    StringPattern.make s mode = some (v,h) := by
  cases ok with
  | literal => rfl
  | called read sum =>
    rw [StringPattern.make,resolves.mpr read]
    rw [converted_exact sum]
    rfl
  | constructed read sum made =>
    rw [StringPattern.make,resolves.mpr read]
    rw [converted_exact sum]
    exact made

theorem finish_exact {h s b v t} (ok : Finished h s b v t) :
    finish h s b = some (v,t) := by
  cases ok with
  | primitive => rfl
  | wrapped read made =>
    rw [finish,ite_eq_left rfl,resolves.mpr read]
    exact made

theorem base_exact {a v t} :
    Flow.Runs machine (checkedBase a) initial v t ↔ receive a = some (v,t) := by
  rw [checked_iff_input]
  constructor
  · rintro ⟨ok,valid⟩
    cases ok with
    | literal made =>
      rw [receive]
      dsimp only [admitted] at valid
      rw [valid]
      exact make_exact made
    | conversion made read text done =>
      rw [receive,made]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [resolves.mpr read]
      rw [converted_exact text]
      exact finish_exact done
  intro ok
  refine ⟨received ok,?_⟩
  cases a with
  | text =>
    obtain ⟨_,yes,_⟩ := Assign.bind_some_iff.mp ok
    exact GeneratorMeta.guarded yes
  | object => rfl

end JsProof.Test262.StringPatternPair.PairFlow
