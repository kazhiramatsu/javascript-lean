import FlowClassRegExpSplitStart
import FlowClassRegExpSpeciesPlan

/-! Use the matcher returned by the species constructor. Allocate the
    output array before coercing the limit. The budget and the language
    limit remain distinct in the entire plan. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SplitSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
open RegExpMatchAll (Matcher)
open ReplacementSchedule (proceed)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Table (S Q R : Type) where
  realm : PatternClone.Methods S Q R
  exec : Matcher → PatternProtocol.Methods S Q R
  setter : Matcher → Dispatcher S Q R

structure Valid (sys : System (Heap S) Q R) (m : Table S Q R) (ops : RegExpSplit.Ops S) :
    Prop where
  realm : PatternClone.Models sys m.realm ops.realm
  exec : ∀ x, PatternProtocol.Models sys (m.exec x) (ops.exec x)
  setter : ∀ x, Dispatches sys (m.setter x) (ops.exec x).setter

variable {m : Table S Q R} {ops : RegExpSplit.Ops S}

def restrict (m : Table S Q R) (ops : RegExpSplit.Ops S)
    (s flags : Text) (r : Matcher) (a : Nat) (lim : Objects.Value) : Code S Q R Objects.Value :=
  let launch := fun n => start (m.exec r) (m.setter r) (ops.exec r)
    (RegExpSplit.request ops s flags r a n) (ops.iterations s)
  if lim = .undef then launch Arrays.maxLength
  else next (PatternActions.number m.realm.conversion ops.realm.strings lim)
    fun n => launch (RegExpSplit.uint n)

theorem restrict_iff (ok : Valid sys m ops) (s flags r a lim) :
    Implements sys (restrict m ops s flags r a lim) (RegExpSplit.restrict ops s flags r a lim) := by
  intro h out t
  dsimp only [restrict,RegExpSplit.restrict]
  by_cases absent : lim = .undef
  · rw [ite_eq_left absent,ite_eq_left absent]
    exact start_iff (ok.exec r) (ok.setter r) ..
  rw [ite_eq_right absent,ite_eq_right absent]
  exact proceed (PatternActions.number_iff (ops := ops.realm.strings) ok.realm.convert lim)
    fun _ => start_iff (ok.exec r) (ok.setter r) ..

def collect (m : Table S Q R) (ops : RegExpSplit.Ops S)
    (s flags : Text) (lim : Objects.Value) (r : Matcher) : Code S Q R Objects.Value :=
  .read fun h =>
    let (array,t) := RegExpMatches.allocate ops.prototype h
    .write t (restrict m ops s flags r array lim)

theorem collect_iff (ok : Valid sys m ops) (s flags lim r) :
    Implements sys (collect m ops s flags lim r) (RegExpSplit.collect ops s flags lim r) := by
  intro h answer t
  rw [collect,Runs.read_iff,RegExpSplit.collect]
  cases RegExpMatches.allocate ops.prototype h
  exact Runs.write_iff.trans (restrict_iff ok ..)

end JsProof.Flow.SplitSchedule
