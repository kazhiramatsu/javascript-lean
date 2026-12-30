import Test262RegExpUnitSequence
import Test262RegExpCell
import Test262RegExpClassCapture
import Test262RegExpGroupViewArrays
import Test262RegExpRangeEval

/-! Compile the same source to the code-unit or code-point machine.
Neither an oracle match nor the assertion's expected value participates
in compilation. No user-visible index state is retained between rows. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpRawUnits
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpSteps (ops)
open RegExpCore (AnswerId Code)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)

inductive Rule where
  | units (body : Code)
  | points (body : Code)

def code (p : RegExpCore.Pattern) : Code := ⟨p,0,false,false,false⟩

def compile (s opts : Text) : Option Rule := do
  guard (RegExpUnicode.checked s && decide (0 < s.length ∧ s.length ≤ 512))
  match opts with
  | [] => return .units (code (← RegExpUnitParts.expression .empty (s.length+1) s))
  | [117] => return .points (code (← RegExpCodePoint.expression false .empty s.length s))
  | _ => none

inductive Compiled (s : Text) : Text → Rule → Prop where
  | units : RegExpUnitParts.Terms s .empty p → Compiled s [] (.units (code p))
  | points : RegExpCodePoint.Terms false s .empty p → Compiled s [117] (.points (code p))

theorem compiled (ok : compile s f = some p) :
    Text.Valid s ∧ 0 < s.length ∧ s.length ≤ 512 ∧ Compiled s f p := by
  obtain ⟨_,legal,hit⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨valid,bounds⟩ := Bool.and_eq_true_iff.mp (RegExpRangeInvalid.guarded legal)
  obtain ⟨lo,hi⟩ := of_decide_eq_true bounds
  refine ⟨RegExpUnicode.valid valid,lo,hi,?_⟩
  split at hit
  next =>
    obtain ⟨_,expr,result⟩ := Assign.bind_some_iff.mp hit
    cases result
    exact .units (RegExpUnitParts.terms expr)
  next =>
    obtain ⟨_,expr,result⟩ := Assign.bind_some_iff.mp hit
    cases result
    exact .points (RegExpCodePoint.terms expr)
  next => cases hit

def accepts : Rule → Text → Bool
  | .units p => RegExpCore.supported p
  | .points p => RegExpUnicode.allowed p

def run : Rule → World → ObjectId → Text → Option (Outcome State AnswerId)
  | .units p => RegExpCore.run ops p
  | .points p => RegExpUnicode.run .ecma2025 ops p

def Executed : Rule → World → ObjectId → Text → Outcome State AnswerId → Prop
  | .units p => RegExpCore.Executed ops p
  | .points p => RegExpUnicode.Executed .ecma2025 ops p

theorem run_iff : run p h i s = some out ↔ Executed p h i s out := by
  cases p with
  | units => exact RegExpCore.run_iff
  | points => exact RegExpUnicode.run_iff

def language : Language Rule := ⟨compile,accepts,run,Executed,run_iff⟩

end JsProof.Test262.RegExpRawUnits
