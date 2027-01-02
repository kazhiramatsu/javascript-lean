import FlowClassRegExpSubstitute

/-! Construct replacements only after the scan is complete. A backwards index suppresses the append but leaves reads and callbacks observable. -/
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

open RegExpReplace (Mode Boxer Current)

def paint (m : Methods S Q R) (ops : RegExpExec.Ops S) (box : Boxer S) (budget : Nat)
    (mode : Mode) (s : Text) (i : ObjectId) (a : Current) :=
  next (extract m ops budget s.length i) fun d =>
  next (substitute m ops box s d mode) fun value =>
    .done (.normal (a.insert s d value))

theorem paint_iff (ok : Models sys m ops) (box budget mode s i a) :
    Implements sys (paint m ops box budget mode s i a)
      (RegExpReplace.paint ops box budget mode s i a) := by
  intro h out t
  rw [paint,RegExpReplace.paint]
  refine proceed (extract_iff ok budget s.length i) ?_
  intro d
  refine proceed (substitute_iff ok box s d mode) ?_
  exact fun _ => Implements.done _

theorem ignored_position (ok : Models sys m ops) {s : Text} {a : Current}
    {box budget i mode d h u value t}
    (read : Runs sys (extract m ops budget s.length i) h (.normal d) u)
    (effect : Runs sys (substitute m ops box s d mode) u (.normal value) t)
    (lt : d.position < a.offset) :
    Runs sys (paint m ops box budget mode s i a) h (.normal a) t :=
  (paint_iff ok ..).mpr (RegExpReplace.backward_effect
    (RegExpReplace.extract_iff.mp ((extract_iff ok ..).mp read))
    (RegExpReplace.replacement_iff.mp ((substitute_iff ok ..).mp effect)) lt)

def render (m : Methods S Q R) (ops : RegExpExec.Ops S) (box : Boxer S)
    (budget : Nat) (mode : Mode) (s : Text) : List ObjectId → Current → Code S Q R Text
  | [],a => .done (.normal (a.result s))
  | i :: rest,a =>
    next (paint m ops box budget mode s i a) (render m ops box budget mode s rest)

theorem render_iff (ok : Models sys m ops) (box budget mode s xs a) :
    Implements sys (render m ops box budget mode s xs a)
      (RegExpReplace.renderAll ops box budget mode s xs a) := by
  induction xs generalizing a with
  | nil => exact Implements.done _
  | cons i xs ih => exact proceed (paint_iff ok box budget mode s i a) ih

theorem rendered (ok : Models sys m ops) {box budget mode s xs h out t} :
    Runs sys (render m ops box budget mode s xs {}) h out t ↔
      RegExpReplace.Rendered ops box budget mode s xs {} h (out,t) :=
  (render_iff ok ..).trans RegExpReplace.renderAll_iff

end JsProof.Flow.ReplacementSchedule
