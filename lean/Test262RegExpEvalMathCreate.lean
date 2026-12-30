import Test262RegExpEvalMathRealm
import ObjectStringExpression

/-! Initialization compiles the actual converted source with the flags
returned by eval. Only the selected non-Unicode modifier grammar can
authorize success. Construction sets lastIndex to positive zero. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpEvalMath
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringFlags (Scope prototype)
open Assignments (ascii)
open RegExpConstructor (Ops ready raw zero sourceKey)

open RegExpEvalInvalid (Argument Executed)

def accepts (s f : Text) : Bool := (RegExpModifier.compile ⟨s,some f⟩).isSome

def ops : Ops State := { RegExpMatch.nativeOps {} 0 none with strings,accepts,getter := StringScripts.getter }

def Constructed (f : Text) : Prop :=
  RegExpConstructor.Built ops before mathId f
    (.normal (ready regexpId pattern f),attached)

theorem initialized {f : Text} (valid : Values.Text.Representable f)
    (ok : accepts pattern f = true) : Constructed f := by
  have flags := Strings.Composition.as_text valid strings pending.2
  have chosen : RegExpConstructor.Selected ops mathId false before (.normal math,before) := rfl
  have input : RegExpConstructor.Converted ops pending.2 math (.normal pattern,pending.2) :=
    tagged.2.2.2.2
  have written : Objects.Set ops.setter pending.2 regexpId lastKey zero (.object regexpId)
      ops.fuel (.normal true,attached) := set_iff.mpr rfl
  exact .normal selected.2.2.1 (.normal chosen (.normal selected.2.2.2
    ⟨rfl,rfl,rfl,.normal input (.normal (Strings.coerce_iff.mp flags)
      ⟨ok,.normal written rfl⟩)⟩))

theorem created {a : Argument} (evaluated : Executed a) (ok : accepts pattern a.result = true) :
    Constructed a.result ∧
    (∃ p, RegExpModifier.Decoded ⟨pattern,some a.result⟩ p) ∧
    RegExpConstructor.run ops before mathId a.result =
      some (.normal (ready regexpId pattern a.result),attached) := by
  have actual := initialized evaluated.1.2.1 ok
  refine ⟨actual,?_,RegExpConstructor.run_iff.mpr actual⟩
  unfold accepts at ok
  cases read : RegExpModifier.compile ⟨pattern,some a.result⟩ with
  | none => rw [read] at ok;cases ok
  | some p => exact ⟨p,RegExpModifier.decoded read⟩

end JsProof.Test262.RegExpEvalMath
