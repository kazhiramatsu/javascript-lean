import Test262RegExpUnicodeMatchArray

/-! Direct search and string replacement use the same internal
Unicode matcher. The inherited flags accessor still controls global
iteration and the advancement after an empty match. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeMatch
open Objects
open Values (Text)
open StringScripts (State)
open RegExpProtocol (Runner Semantics Sound)
open StringMatchIterator (builtinExec)

def ops (src : Option RegExpProtocol.Instance) (ms : StringCast.Registry) :
    Objects.RegExpMatches.Ops State :=
  let old := RegExpMatches.ops src ms
  let exec := RegExpUnicode.dispatch (RegExpThrow.ops ms) (RegExpQuery.slots src) builtinExec
  {old with exec := {exec with getter := old.exec.getter}}

def search : Runner := fun src ms => Objects.RegExpQuery.run (ops src ms).exec

def Searched : Semantics := fun src ms => Objects.RegExpQuery.Executed (ops src ms).exec

theorem searched : Sound search Searched := fun ok => Objects.RegExpQuery.run_iff.mp ok

def replacement (r : Text) : Runner :=
  fun src ms h v arg => RegExpSubstitution.applyCall (ops src ms) h v arg (.primitive (.text r))

def Replaced (r : Text) : Semantics :=
  fun src ms h v arg => RegExpSubstitution.Applied (ops src ms) h v arg (.primitive (.text r))

theorem replaced (r : Text) : Sound (replacement r) (Replaced r) :=
  fun ok => RegExpSubstitution.applied_iff.mp ok

def scalar (p : RegExpSyntax.Literal) (s : Text) (wanted : RegExpProtocol.Expected) :
    RegExpProtocol.Program := ⟨none,[⟨.literal p,.primitive (.text s),wanted⟩]⟩

end JsProof.Test262.RegExpUnicodeMatch
