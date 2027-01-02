import FlowClassRegExpNamedCommit
import FlowClassRegExpDynamic
import ObjectRegExpNamedMethod

/-! Dispatch the same named groups through code-unit and Unicode matching.
    Every new attempt starts after the previous call's committed effects. -/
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

def namedSearch (p : RegExpNames.Program) (s : Text) (n : Number) :
    Plan (Heap S) Q R (Option Hit) :=
  if p.unicode then unicodeScan .ecma2025 p.code s n
  else choose p.code (RegExpCore.compile p.code.fold p.code.pattern) s n

theorem namedSearch_iff (p s n) :
    Implements sys (namedSearch p s n) (fun h => some (p.find s n,h)) := by
  intro h out t
  rw [namedSearch,RegExpNames.Program.find]
  cases p.unicode
  · exact standard ..
  · exact unicodeScan_iff ..

def named (m : Methods S Q R) (ops : Ops S) (p : RegExpNames.Program) (i : ObjectId)
    (s : Text) : Code S Q R AnswerId :=
  fromCursor m ops i (RegExpUnicode.allowed p.code s) fun n =>
    ordered (namedSearch p s n) (namedCommit m ops p s i)

theorem named_iff (ok : Models sys m ops) (p i s) :
    Implements sys (named m ops p i s) (fun h => RegExpNames.run ops p h i s) :=
  fromCursor_iff ok i (RegExpUnicode.allowed p.code s)
    (finish := RegExpNames.search ops p s i)
    (fun n => ordered_iff (namedSearch_iff p s n)
      (commit := RegExpNames.publish ops p s i) (namedCommit_iff ok p s i))

theorem named_executed (ok : Models sys m ops) {p i s h out t} :
    Runs sys (named m ops p i s) h out t ↔ RegExpNames.Executed ops p h i s (out,t) :=
  (named_iff ok p i s).trans RegExpNames.run_iff

theorem named_installed (ok : Models sys m ops) (slots fn) :
    PatternProtocol.Models sys
      (PatternProtocol.Dynamic.install (named m ops) m slots fn)
      (RegExpNames.dispatch ops slots fn) := by
  have shared := PatternProtocol.Dynamic.installed ok (run := RegExpNames.run) (named_iff ok) slots fn
  refine ⟨⟨shared.conversion.get,shared.conversion.callable,?_⟩,shared.getter,?_⟩
  · intro v recv args h out t
    rw [shared.conversion.call v recv args]
    dsimp only [RegExpDynamic.dispatch,RegExpNames.dispatch,RegExpDynamic.invoke,RegExpNames.invoke]
    by_cases yes : v = .object fn
    · rw [ite_eq_left yes,ite_eq_left yes]
      rcases recv with _|i|_ <;> try rfl
      rcases args with _|⟨a,tail⟩ <;> try rfl
      rcases a with (_|_|_|_|s|_)|_|_ <;> try rfl
      cases tail <;> try rfl
      dsimp only [RegExpDynamic.builtin,RegExpNames.builtin]
      cases slots i <;> rfl
    rw [ite_eq_right yes,ite_eq_right yes]
  · intro i s h out t
    rw [shared.builtin i s]
    dsimp only [RegExpDynamic.dispatch,RegExpNames.dispatch,RegExpDynamic.builtin,RegExpNames.builtin]
    cases slots i <;> rfl

end JsProof.Flow.PatternActions
