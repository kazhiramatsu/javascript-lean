import Test262StringReplaceMath
import Test262Reflexivity

/-! These are kernel-only controls. The source reader and projected
length proof never allocate the large runtime string. -/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

namespace JsProof.Test262.StringReplaceMath.Boundary
open Objects.Compound.Power (ExactAt)
open Objects.RegExpCore (initial)

theorem corrected (exact : ExactAt engine 2 35) :
    Harness.same (actual output) (.number (engine (.ofNat 2) (.ofNat 35))) = true := by
  rw [actual,exact,exact_length]
  rfl

theorem unlike :
    (Seen.mk (some output) (some false)).assigned ≠ (Seen.mk none none).assigned := by
  intro h
  cases h

theorem greedy_small : matcher.attempt 0 [49,49,49] = some (finish 3) := matched 2

theorem smaller_seed :
    Puffed [36,49] 16 3 (Objects.Strings.Build.copies [36,49] (2^3)) :=
  puff two_valid (by decide) (by decide) rfl rfl

theorem other_power : check ⟨([49],20),([36,49],16),35⟩ = false := by kernel_rfl

theorem other_seed : check ⟨([49],20),([36,50],16),36⟩ = false := by kernel_rfl

theorem hidden_catch :
    parse r#"// A synthetic test of escaped seeds and empty catch.
function puff(x, n)
{
    while(x.length < n)
        x += x;
    return x.substring(0, n);
}
var x = puff("\x31", 1 << 20);
var rep = puff("\u0024\x31", 1 << 16);
try
{
    var y = x.replace(/(.+)/g, rep);
    assert.sameValue(y.length, Math.pow(2, 36));
}
catch (e)
{
  // No additional statements are allowed.
  throw e;
}"# = none := by kernel_rfl

theorem wrong_shift :
    invocation "var x = puff(" (bytes "var x = puff(\"1\", 1 >> 20);") = none := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceMath.Boundary.corrected
#print axioms JsProof.Test262.StringReplaceMath.Boundary.unlike
#print axioms JsProof.Test262.StringReplaceMath.Boundary.greedy_small
#print axioms JsProof.Test262.StringReplaceMath.Boundary.smaller_seed
#print axioms JsProof.Test262.StringReplaceMath.Boundary.other_power
#print axioms JsProof.Test262.StringReplaceMath.Boundary.other_seed
#print axioms JsProof.Test262.StringReplaceMath.Boundary.hidden_catch
#print axioms JsProof.Test262.StringReplaceMath.Boundary.wrong_shift

end JsProof.Test262.StringReplaceMath.Boundary
