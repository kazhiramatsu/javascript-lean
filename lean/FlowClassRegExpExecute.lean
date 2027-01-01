import FlowClassRegExpCommit
import ObjectRegExpEntry

/-! One RegExpBuiltinExec schedule for the two matcher compilers. The
    get and numeric conversion still execute when the offset is ignored. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
open RegExpCore (AnswerId Matcher supported)
open RegExpUnit (Ops)
variable {m : Methods S Q R} {ops : Ops S}

def run (m : Methods S Q R) (ops : Ops S) (p : RegExpCore.Code) (pattern : Matcher)
    (i : ObjectId) (s : Text) : Code S Q R AnswerId :=
  if supported p s then
    next (OrdinaryAccess.get m.getter i RegExpExec.lastKey (.object i) ops.fuel) fun v =>
      next (number m.conversion ops.strings v) fun n =>
        (choose p pattern s n).bind (commit m ops p s i)
  else .blocked "unsupported pattern or subject"

theorem schedule (ok : Models sys m ops) (p : RegExpCore.Code) (pattern : Matcher)
    (i s) (f : Number → RegExpCore.Result)
    (actual : ∀ n, Implements sys (choose p pattern s n) (fun h => some (f n,h))) :
    Implements sys (run m ops p pattern i s) fun h =>
      if supported p s then
        Outcome.after (Objects.get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel)
          fun v t => Outcome.after (Strings.toNumber ops.strings t v)
            fun n => RegExpCore.commit ops p s i (f n)
      else none := by
  intro h out t
  rw [run]
  cases supported p s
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

def builtin (m : Methods S Q R) (ops : Ops S) (p : RegExpCore.Code) (i : ObjectId) (s : Text) :=
  run m ops p (RegExpCore.compile p.fold p.pattern) i s

theorem builtin_iff (ok : Models sys m ops) (p i s) :
    Implements sys (builtin m ops p i s) (fun h => RegExpCore.run ops p h i s) :=
  schedule ok p _ i s (p.seek s) (standard p s)

def localFlags (m : Methods S Q R) (ops : Ops S) (p : RegExpContext.Rule)
    (i : ObjectId) (s : Text) :=
  run m ops p.header (RegExpContext.compile s p.modes p.body) i s

theorem local_iff (ok : Models sys m ops) (p i s) :
    Implements sys (localFlags m ops p i s) (fun h => RegExpContext.run ops p h i s) :=
  schedule ok p.header _ i s (p.search s) (context p s)

theorem executed (ok : Models sys m ops) {p i s h out t} :
    Runs sys (builtin m ops p i s) h out t ↔ RegExpCore.Executed ops p h i s (out,t) :=
  (builtin_iff ok p i s).trans RegExpCore.run_iff

theorem executed_context (ok : Models sys m ops) {p i s h out t} :
    Runs sys (localFlags m ops p i s) h out t ↔ RegExpContext.Executed ops p h i s (out,t) :=
  (local_iff ok p i s).trans RegExpContext.run_iff

end JsProof.Flow.PatternActions
