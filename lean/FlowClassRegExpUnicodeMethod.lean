import FlowClassRegExpUnicodeExec
import FlowClassRegExpDynamic
import ObjectRegExpUnicode

/-! Install the Unicode matcher on top of the generic dynamic exec protocol.
    Calls not targeting the intrinsic still use the supplied methods. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
open RegExpCore (Hit AnswerId)
open RegExpUnit (Ops)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def unicodeMethods (m : Methods S Q R) (ops : Ops S) (slots : RegExpCore.Slots) (fn : ObjectId) :=
  PatternProtocol.Dynamic.install (unicode .ecma2025 m ops) m slots fn

theorem unicode_installed (ok : Models sys m ops) (slots fn) :
    PatternProtocol.Models sys (unicodeMethods m ops slots fn) (RegExpUnicode.dispatch ops slots fn) := by
  unfold unicodeMethods
  have shared := PatternProtocol.Dynamic.installed ok (run := RegExpUnicode.run .ecma2025)
    (unicode_iff ok .ecma2025) slots fn
  refine ⟨⟨shared.conversion.get,shared.conversion.callable,?_⟩,shared.getter,?_⟩
  · intro v recv args h out t
    rw [shared.conversion.call v recv args]
    dsimp only [RegExpDynamic.dispatch,RegExpUnicode.dispatch,RegExpDynamic.invoke,RegExpUnicode.invoke]
    by_cases yes : v = .object fn
    · rw [ite_eq_left yes,ite_eq_left yes]
      rcases recv with _|i|_ <;> try rfl
      rcases args with _|⟨a,tail⟩ <;> try rfl
      rcases a with (_|_|_|_|s|_)|_|_ <;> try rfl
      cases tail <;> try rfl
      dsimp only [RegExpDynamic.builtin,RegExpUnicode.builtin]
      cases slots i <;> rfl
    rw [ite_eq_right yes,ite_eq_right yes]
  · intro i s h out t
    rw [shared.builtin i s]
    dsimp only [RegExpDynamic.dispatch,RegExpUnicode.dispatch,RegExpDynamic.builtin,RegExpUnicode.builtin]
    cases slots i <;> rfl

end JsProof.Flow.PatternActions
