import Test262RegExpPatternSource
import ObjectRegExpNamedDispatch
import Test262RegExpTemplateCall

/-! The intrinsic RegExpExec uses the actual code associated with the
fresh receiver. Global replacement reuses each new lastIndex value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPatternSource
open Objects
open Values (Text)
open RegExpTemplate (Frame text native)
open StringScripts (State World proto)
open StringMatchIterator (builtinExec)
open Strings.Protocol (Input getV)

def slots (x : Frame) (p : Objects.RegExpContext.Rule) : RegExpDynamic.Slots Objects.RegExpContext.Rule :=
  fun i => if i = x.id then some p else none

theorem branded (x : Frame) (p : Objects.RegExpContext.Rule) :
    slots x p x.id = some p ∧ StringFlags.original x.scope x.id = some x.flags :=
  ⟨ite_eq_left rfl,(RegExpTemplate.original x).2⟩

def library (x : Frame) (p : Objects.RegExpContext.Rule) : Objects.RegExpMatches.Ops State :=
  {RegExpTemplate.library x with
    exec := RegExpDynamic.dispatch Objects.RegExpContext.run (native x) (slots x p) builtinExec}

theorem intrinsic {x : Frame} {p : Objects.RegExpContext.Rule}
    (found : RegExpExec.Read (library x p).exec h x.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.run (library x p).exec h x.id s = some out ↔
      Objects.RegExpContext.Executed (native x) p t x.id s out := by
  dsimp only [library]
  rw [RegExpDynamic.dynamic Objects.RegExpContext.run (ops := native x) (fn := builtinExec)
    found (branded x p).1]
  exact Objects.RegExpContext.run_iff

def dispatch (x : Frame) (p : Objects.RegExpContext.Rule) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject,r] => if fn = .object StringFlags.replace then
      RegExpSubstitution.applyCall (library x p) h receiver subject r
    else none
  | _ => none

def protocol (x : Frame) (p : Objects.RegExpContext.Rule) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x p}

end JsProof.Test262.RegExpPatternSource
