import FlowClassRegExpExecute

/-! Parameterize the subject check independently of the matcher and
    the lastIndex policy. This permits restricted Unicode alphabets
    without changing any read or write in the ordinary execution. -/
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

def admitted (m : Methods S Q R) (ops : Ops S) (p : RegExpCore.Code) (pattern : Matcher)
    (i : ObjectId) (s : Text) (available : Bool) : Code S Q R AnswerId :=
  if available then
    next (OrdinaryAccess.get m.getter i RegExpExec.lastKey (.object i) ops.fuel) fun v =>
      next (number m.conversion ops.strings v) fun n =>
        (choose p pattern s n).bind (commit m ops p s i)
  else .blocked "unsupported pattern or subject"

theorem admitted_iff (ok : Models sys m ops) (p : RegExpCore.Code) (pattern : Matcher)
    (i s available) (f : Number → RegExpCore.Result)
    (actual : ∀ n, Implements sys (choose p pattern s n) (fun h => some (f n,h))) :
    Implements sys (admitted m ops p pattern i s available) fun h =>
      if available then
        Outcome.after (Objects.get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel)
          fun v t => Outcome.after (Strings.toNumber ops.strings t v)
            fun n => RegExpCore.commit ops p s i (f n)
      else none := by
  intro h out t
  rw [admitted]
  cases available
  · exact Implements.blocked _
  · refine chain (OrdinaryAccess.get_iff ok.getter i RegExpExec.lastKey (.object i) ops.fuel)
      (k := fun v => next (number m.conversion ops.strings v) fun n =>
        (choose p pattern s n).bind (commit m ops p s i))
      (g := fun v u => Outcome.after (Strings.toNumber ops.strings u v)
        fun n => RegExpCore.commit ops p s i (f n)) ?_
    intro v
    refine chain (number_iff ok.conversion v)
      (k := fun n => (choose p pattern s n).bind (commit m ops p s i))
      (g := fun n => RegExpCore.commit ops p s i (f n)) ?_
    intro n
    exact Implements.bind (actual n) (next := RegExpCore.commit ops p s i)
      (fun r => commit_iff ok p s i r)

end JsProof.Flow.PatternActions
