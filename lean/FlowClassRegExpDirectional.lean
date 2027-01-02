import FlowClassRegExpAdmitted
import ObjectRegExpDirectionalExec

/-! Directional captures use the same cursor progression and commit as
    the ordinary engine. Only the continuation passed to scan changes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code)
open Effect (Implements)
open RegExpDirections (Rule)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpUnit.Ops S}

def directional (p : Rule) (s : Text) :=
  RegExpDirections.compile s p.modes .forward p.body

theorem direction (p : Rule) (s n) :
    Implements sys (choose p.header (directional p s) s n)
      (fun h => some (p.search s n,h)) := by
  intro w r t
  dsimp only [choose,RegExpDirections.Rule.search]
  by_cases within : p.header.start n ≤ s.length
  · rw [ite_eq_left within,ite_eq_left within]
    exact scan_iff ..
  rw [ite_eq_right within,ite_eq_right within]
  exact Implements.done _

def find (m : Methods S Q R) (ops : RegExpUnit.Ops S) (p : Rule) (i : ObjectId) (s : Text) :
    Code S Q R RegExpCore.AnswerId :=
  admitted m ops p.header (directional p s) i s (RegExpDirections.supported p s)

theorem find_iff (ok : Models sys m ops) (p i s) :
    Implements sys (find m ops p i s) (fun h => RegExpDirections.run ops p h i s) :=
  admitted_iff ok p.header (directional p s) i s _ (p.search s) (direction p s)

theorem directional_iff (ok : Models sys m ops) {p i s h result t} :
    Runs sys (find m ops p i s) h result t ↔
      RegExpDirections.Executed ops p h i s (result,t) :=
  (find_iff ok p i s).trans RegExpDirections.run_iff

end JsProof.Flow.PatternActions
