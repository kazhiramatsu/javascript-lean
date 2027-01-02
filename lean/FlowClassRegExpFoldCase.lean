import FlowClassRegExpAdmitted
import ObjectRegExpFoldExec

/-! User flags govern the top-level cursor. Local modifiers only
    change the matcher, with each retry starting at a fresh position. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
open RegExpCore (AnswerId Matcher)
open RegExpUnit (Ops)
variable {m : Methods S Q R} {ops : Ops S}

open Objects.RegExpFold (Rule)
open RegExpCore (Hit)
variable {W : Type} {vm : System W Q R}
theorem folded_choice (p : Rule) (s n) :
    Implements vm (choose p.header (RegExpFold.compile s p.alphabet p.mode p.body) s n)
      (fun h => some (p.search s n,h)) := by
  intro w r t
  dsimp only [choose,RegExpFold.Rule.search]
  by_cases within : p.header.start n ≤ s.length
  · rw [ite_eq_left within,ite_eq_left within]
    exact scan_iff ..
  rw [ite_eq_right within,ite_eq_right within]
  exact Implements.done _


def folded (m : Methods S Q R) (ops : Ops S) (p : Rule) (i : ObjectId) (s : Text) :=
  admitted m ops p.header (RegExpFold.compile s p.alphabet p.mode p.body) i s (RegExpFold.supported s)

theorem folded_iff (ok : Models sys m ops) (p i s) :
    Implements sys (folded m ops p i s) (fun h => RegExpFold.run ops p h i s) :=
  admitted_iff ok p.header _ i s _ (p.search s) (folded_choice p s)

theorem executed_folded (ok : Models sys m ops) {p i s h out t} :
    Runs sys (folded m ops p i s) h out t ↔ RegExpFold.Executed ops p h i s (out,t) :=
  (folded_iff ok p i s).trans RegExpFold.run_iff

end JsProof.Flow.PatternActions
