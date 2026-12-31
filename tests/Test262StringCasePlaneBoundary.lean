import Test262StringCasePlane
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCasePlane.Boundary

theorem early_close : annotate ['x','*','/',';'] = "" := by kernel_rfl
theorem nested : annotate ['/','*'] = "" := by kernel_rfl
theorem hidden : annotate ['x','\n','y'] = "" := by kernel_rfl
theorem non_ascii : annotate ['x',Char.ofNat 0x2028] = "" := by kernel_rfl
theorem reordered : ¬ Passed [entry 1,entry 0] 1 := by
  intro ok
  have hit := ok.required (by decide) (i:=0) (by decide)
  have same : ([1] : Values.Text) = [0] :=
    congrArg Pair.upper (Option.some.inj hit)
  cases same
theorem missing : ¬ Passed [entry 0] 1 := by
  intro ok
  have hit := ok.required (by decide) (i:=1) (by decide)
  cases hit
theorem wrong_lower : ¬ Passed [⟨[0],[32]⟩] 0 := by
  intro ok
  have hit := ok.required (by decide) (i:=0) (by decide)
  have same : ([32] : Values.Text) = [0] :=
    congrArg Pair.lower (Option.some.inj hit)
  cases same
theorem extra_notes : lines [entry 0] [['A'],['B']] = [line (entry 0) ['A']] := by kernel_rfl
theorem no_notes : lines [entry 0] [] = [line (entry 0) []] := by kernel_rfl

#print axioms JsProof.Test262.StringCasePlane.Boundary.early_close
#print axioms JsProof.Test262.StringCasePlane.Boundary.nested
#print axioms JsProof.Test262.StringCasePlane.Boundary.hidden
#print axioms JsProof.Test262.StringCasePlane.Boundary.non_ascii
#print axioms JsProof.Test262.StringCasePlane.Boundary.reordered
#print axioms JsProof.Test262.StringCasePlane.Boundary.missing
#print axioms JsProof.Test262.StringCasePlane.Boundary.wrong_lower
#print axioms JsProof.Test262.StringCasePlane.Boundary.extra_notes
#print axioms JsProof.Test262.StringCasePlane.Boundary.no_notes

end JsProof.Test262.StringCasePlane.Boundary
