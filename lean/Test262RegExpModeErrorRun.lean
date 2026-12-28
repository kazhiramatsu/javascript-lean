import ObjectRegExpModeHeader
import ObjectRegExpSyntaxError
import Test262RegExpInvalidRealm

/-! An ordinary RegExp(pattern, flags) call with a primitive
pattern cannot take the constructor-identity shortcut. The pattern
header must violate the grammar with otherwise valid flags before
assert.throws may be discharged. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModeError
open Objects
open RegExpInvalid (initial ops regexpName syntaxName syntaxPrototype raised inherited installed observed)
open RegExpModeHeader (invalid Rejected rejected)

abbrev Program := RegExpFault.Input

def check (x : Program) :=
  (Strings.allowed x.pattern && Strings.allowed x.code) && invalid x.pattern x.code

structure Verified (x : Program) : Prop where
  errorName : syntaxName.Read initial
  entered : regexpName.Read initial
  primitive : ops.strings.isRegExp initial x.value = some (.normal false,initial)
  prototype : Get ops.getter initial ops.ctor RegExpConstructor.protoKey (.object ops.ctor)
    ops.fuel (.normal (.object ops.proto),initial)
  malformed : Rejected x.pattern x.code
  thrown : RegExpSyntaxError.Raised ops invalid syntaxPrototype x initial raised.1 raised.2
  expected : inherited.Read raised.2

theorem verified (ok : check x = true) : Verified x := by
  obtain ⟨small,bad⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨installed.1,installed.2.2.1,rfl,installed.2.2.2,rejected bad,
    RegExpSyntaxError.raised rfl installed.2.2.2 small bad syntaxPrototype,observed.2.2⟩

theorem Verified.stops (v : Verified x) (next : Objects.Value → StringScripts.World →
    Option (Outcome StringScripts.State A)) :
    Outcome.after (RegExpSyntaxError.run ops invalid syntaxPrototype x initial) next =
      some (.throwValue (.object raised.1),raised.2) :=
  RegExpSyntaxError.interrupted v.thrown next

end JsProof.Test262.RegExpModeError
