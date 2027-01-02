import FlowClassRegExpUnitWrite

/-! Read lastIndex through Get and run ToNumber even when a
    non-global, non-sticky matcher will start at zero. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SingleUnit
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
open RegExpUnit (Ops Position Answer)
open PatternActions (Methods Models)
variable {S Q R W : Type} {sys : System (Heap S) Q R} {vm : System W Q R}
variable {m : Methods S Q R} {ops : Ops S}

open PatternActions (number number_iff)

def run (m : Methods S Q R) (ops : Ops S) (p : RegExpUnit.Code)
    (i : ObjectId) (s : Text) : Code S Q R Answer :=
  next (OrdinaryAccess.get m.getter i RegExpExec.lastKey (.object i) ops.fuel) fun v =>
    next (number m.conversion ops.strings v) fun n =>
      (choose p s n).bind (commit m ops p s i)

theorem run_iff (ok : Models sys m ops) (p i s) :
    Implements sys (run m ops p i s) (fun h => RegExpUnit.run ops p h i s) := by
  refine chain (OrdinaryAccess.get_iff ok.getter i RegExpExec.lastKey (.object i) ops.fuel)
    (g := fun v u => Outcome.after (Strings.toNumber ops.strings u v)
      fun n => RegExpUnit.update ops p s i (p.seek s n)) ?_
  intro v
  refine chain (number_iff ok.conversion v)
    (g := fun n => RegExpUnit.update ops p s i (p.seek s n)) ?_
  intro n
  exact Implements.bind (choose_iff p s n) (next := RegExpUnit.update ops p s i)
    (fun pos => commit_iff ok p s i pos)

theorem executed (ok : Models sys m ops) {p i s h out t} :
    Runs sys (run m ops p i s) h out t ↔ RegExpUnit.Executed ops p h i s (out,t) :=
  (run_iff ok p i s).trans RegExpUnit.run_iff

theorem halted {p i s h v t e u}
    (read : Runs sys (OrdinaryAccess.get m.getter i RegExpExec.lastKey (.object i) ops.fuel)
      h (.normal v) t)
    (bad : Runs sys (number m.conversion ops.strings v) t (.throwValue e) u) :
    Runs sys (run m ops p i s) h (.throwValue e) u :=
  .bind read (.bind bad .done)

end JsProof.Flow.SingleUnit
