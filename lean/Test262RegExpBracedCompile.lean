import Test262RegExpBracedLegacy

/-! No bound on the number of leading zeroes. The independent term
budget counts atoms and assertions, never digits of an escape. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)

def compile (s : Text) : Text → Option Rule
  | [] => do return .units (code (← legacy s))
  | [117] => do return .points (code (← RegExpCodePoint.expression false .empty 64 s))
  | _ => none

inductive Compiled (s : Text) : Text → Rule → Prop where
  | units : Legacy s p → Compiled s [] (.units (code p))
  | points : RegExpCodePoint.Terms false s .empty p → Compiled s [117] (.points (code p))

theorem compiled (ok : compile s f = some p) : Compiled s f p := by
  unfold compile at ok
  split at ok
  next =>
    obtain ⟨_,made,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .units (parsed_legacy made)
  next =>
    obtain ⟨_,made,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .points (RegExpCodePoint.terms made)
  next => cases ok

def language : Language Rule :=
  ⟨compile,RegExpRawUnits.accepts,RegExpRawUnits.run,RegExpRawUnits.Executed,
    RegExpRawUnits.run_iff⟩

theorem decoded (ok : Entered language r x p i u) : Compiled x.pattern x.flags p := by
  obtain ⟨_,_,_,_,_,hit,_⟩ := ok.initialized
  exact compiled hit

end JsProof.Test262.RegExpBraced
