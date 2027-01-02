import FlowClassRegExpCursorUpdate

/-! The same code-point scanner handles either revision of the initial
    offset policy. Materialization uses the ordinary lastIndex writer. -/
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

open RegExpUnicode (Edition allowed)

def unicode (book : Edition) (m : Methods S Q R) (ops : Ops S) (p : RegExpCore.Code)
    (i : ObjectId) (s : Text) : Code S Q R AnswerId :=
  fromCursor m ops i (allowed p s) fun n =>
    ordered (unicodeScan book p s n) (commit m ops p s i)

theorem unicode_iff (ok : Models sys m ops) (book p i s) :
    Implements sys (unicode book m ops p i s)
      (fun h => RegExpUnicode.run book ops p h i s) :=
  fromCursor_iff ok i (allowed p s)
    (finish := RegExpUnicode.publish book ops p s i)
    (fun n => ordered_iff (unicodeScan_iff book p s n)
      (commit := RegExpCore.commit ops p s i) (commit_iff ok p s i))

theorem fullUnicode {book p i s h out t} (ok : Models sys m ops) :
    Runs sys (unicode book m ops p i s) h out t ↔
      RegExpUnicode.Executed book ops p h i s (out,t) :=
  (unicode_iff ok book p i s).trans RegExpUnicode.run_iff

end JsProof.Flow.PatternActions
