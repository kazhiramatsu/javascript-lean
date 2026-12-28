import Test262BlockSwitchResult

namespace JsProof.Test262.BlockSwitchResult.Tests

example (fallback : Bool) :
    (BlockRedeclare.post false (.branch fallback)).globals.own (GeneratorMeta.key "g") =
      some (BlockRedeclare.data BlockRedeclare.fnValue) ∧
    ¬ Normal false BlockRedeclare.fnValue := by
  exact ⟨(effects false fallback).global,(effects false fallback).excluded⟩

example (v : GeneratorMeta.V) : ¬ Normal false v :=
  fun h => by cases (normal_iff false v |>.mp h).1

example : Normal true .undef := rfl

#print axioms JsProof.Test262.BlockSwitchResult.pass_both
#print axioms JsProof.Test262.BlockSwitchResult.replay
#print axioms JsProof.Test262.BlockSwitchResult.if_empty

end JsProof.Test262.BlockSwitchResult.Tests
#print axioms JsProof.Test262.BlockSwitchResult.normal_iff
#print axioms JsProof.Test262.BlockSwitchResult.no_function
#print axioms JsProof.Test262.BlockSwitchResult.effects
#print axioms JsProof.Test262.BlockSwitchResult.parsed_iff
