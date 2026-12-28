import Test262RegExpUnicodeLiteral

/-! The ordinary species construction checks the original pattern
and sticky flags. Only the dispatch of the resulting Unicode splitter
changes. The selected matcher runs under the ES2025 index rule. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeSplit
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpMatchAll (Matcher)
open RegExpParts (Literal standard budget recognized)
open StringMatchIterator (builtinExec)

def dispatch (p : Literal) (m : Matcher) :=
  RegExpUnicode.dispatch (RegExpThrow.ops []) (p.code m) builtinExec

def ops (src : Option RegExpProtocol.Instance) (p : Literal) : RegExpSplit.Ops State :=
  ⟨standard src (some p) [],dispatch p,RegExpSteps.ops.arrayPrototype,budget,512⟩

theorem reads_original (p : Literal) (i : ObjectId) (s : Text) (h : World) :
    let m := RegExpConstructor.ready i p.pattern p.flags
    p.clone.sticky = true ∧ p.clone.pattern = p.parsed.code.pattern ∧
      (dispatch p m).builtin h i s =
        RegExpUnicode.run .ecma2025 (RegExpThrow.ops []) p.clone h i s := by
  refine ⟨rfl,rfl,?_⟩
  change RegExpUnicode.builtin _ (p.code (RegExpConstructor.ready i p.pattern p.flags)) h i s = _
  rw [RegExpUnicode.builtin,recognized]

theorem dynamic {p : Literal} {i : ObjectId} {s : Text} {h t : World}
    (read : RegExpExec.Read (dispatch p (RegExpConstructor.ready i p.pattern p.flags)) h i
      RegExpExec.execKey (.normal (.object builtinExec),t)) :
    RegExpExec.run (dispatch p (RegExpConstructor.ready i p.pattern p.flags)) h i s =
      RegExpUnicode.run .ecma2025 (RegExpThrow.ops []) p.clone t i s :=
  RegExpUnicode.dynamic read (recognized p i)

end JsProof.Test262.RegExpUnicodeSplit
