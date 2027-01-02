import FlowClassRegExpExtract

/-! Consume replacement references from the template only. Named references cause fresh Get operations, even if the same name was already observed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ReplacementSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open RegExpReplace (Capture Captures Material)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}

open RegExpReplace (Piece pick prepend)

def piece (m : Methods S Q R) (ops : RegExpExec.Ops S) : Piece → Code S Q R Text
  | .fixed text => .done (.normal text)
  | .field i name => next (get m ops i (.string name)) fun v =>
      next (asCapture m ops v) fun d => .done (.normal (d.getD []))

theorem piece_iff (ok : Models sys m ops) (p : Piece) :
    Implements sys (piece m ops p) (fun h => RegExpReplace.evaluate ops h p) := by
  cases p with
  | fixed => exact Implements.done _
  | field i name =>
    intro h a t
    dsimp only [piece,RegExpReplace.evaluate]
    refine proceed (get_iff ok i (.string name)) ?_
    intro v
    refine proceed (asCapture_iff ok v) ?_
    exact fun _ => Implements.done _

def expand (m : Methods S Q R) (ops : RegExpExec.Ops S) (s : Text) (d : Material)
    (groups : Option ObjectId) : Nat → Text → Code S Q R Text
  | _,[] => .done (.normal [])
  | 0,_ :: _ => .blocked "replacement reference budget"
  | fuel+1,c :: tail =>
    let (p,rest) := pick s d groups c tail
    next (piece m ops p) fun first =>
      Coercion.transform (expand m ops s d groups fuel rest) (prepend first)

theorem expand_iff (ok : Models sys m ops) (s d g fuel input) :
    Implements sys (expand m ops s d g fuel input)
      (RegExpReplace.expand ops s d g fuel input) := by
  induction fuel generalizing input with
  | zero =>
    cases input with
    | nil => exact Implements.done _
    | cons => exact Implements.blocked _
  | succ n ih =>
    cases input with
    | nil => exact Implements.done _
    | cons c tail =>
      intro h out t
      rw [expand,RegExpReplace.expand]
      cases pick s d g c tail with
      | mk p rest =>
        dsimp only
        refine proceed (piece_iff ok p) ?_
        exact fun first => ObjectEffect.map (ih rest) (prepend first)

theorem expands (ok : Models sys m ops) {s d g input h a t} :
    Runs sys (expand m ops s d g input.length input) h a t ↔
      RegExpReplace.Expands ops s d g input h (a,t) :=
  (expand_iff ok s d g _ input).trans RegExpReplace.substitute_iff

end JsProof.Flow.ReplacementSchedule
