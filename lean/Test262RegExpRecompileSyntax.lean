import ObjectRegExpRecompileFlags
import Test262RegExpCell
import Test262RegExpSourceRealm

/-! ASCII letters, numbers, spaces, dot and anchors use the existing
context matcher. A Unicode mode expression uses its own code-point
machine. Omitted patterns become the empty String. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRecompile
open Objects
open Values (Text)
open RegExpCell (Rule)
open Objects.RegExpRecompile (Slots Runtime Memory)
open StringScripts (State getter)

def derive (s f : Text) : Option Rule := do
  if f.contains 117 then return .points (← RegExpCodePoint.compile s f)
  else if s.all RegExpCell.plain then
    return .units (← RegExpModifier.compile ⟨s,some f⟩).rule
  else none

def language : RegExpSetSite.Language Rule :=
  {RegExpCell.language with compile := derive}

def runtime : Runtime Rule State :=
  ⟨Objects.RegExpRecompile.checked derive,fun _ _ => none,getter⟩

abbrev Machine := Memory Rule State
abbrev Parsed := Slots Rule

theorem syntax_error {m t : Machine} (bad : Objects.RegExpRecompile.Finished runtime m i s f (.syntaxError,t)) :
    m = t ∧ (RegExpFault.Rejects s f ∨ RegExpStrict.Rejected s f) :=
  Objects.RegExpRecompile.no_commit (parser := derive) rfl bad

theorem valid (ok : runtime.classify s f = some (.valid p)) :
    language.compile s f = some p := Objects.RegExpRecompile.validated ok

end JsProof.Test262.RegExpRecompile
