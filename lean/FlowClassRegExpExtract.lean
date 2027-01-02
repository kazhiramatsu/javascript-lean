import FlowClassRegExpCapture

/-! A result can be an arbitrary object. Read length, matched text and index first. Reject counts above the bound before observing any capture or groups. -/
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

open ArraySearch (toLength truncate)

def number (m : Methods S Q R) (ops : RegExpExec.Ops S) (i : ObjectId) (k : Key) :=
  next (get m ops i k) (PatternActions.number m.conversion ops.strings)

theorem number_iff (ok : Models sys m ops) (i k) :
    Implements sys (number m ops i k) (fun h => RegExpReplace.number ops h i k) :=
  proceed (get_iff ok i _) (fun v => PatternActions.number_iff (ops := ops.strings) ok.conversion v)

def fields (m : Methods S Q R) (ops : RegExpExec.Ops S) (budget i n : Nat) (s : Text)
    (pos : Nat) : Code S Q R Material :=
  if n ≤ budget then next (collect m ops i n 1) fun cs =>
    next (get m ops i RegExpUnit.groupsKey) fun groups => .done (.normal ⟨s,pos,cs,groups⟩)
  else .blocked "too many captures"

theorem fields_iff (ok : Models sys m ops) (budget i n s pos) :
    Implements sys (fields m ops budget i n s pos)
      (fun h => RegExpReplace.captures ops budget h i n s pos) := by
  intro h out t
  dsimp only
  rw [fields,RegExpReplace.captures]
  by_cases small : n ≤ budget
  · rw [ite_eq_left small,ite_eq_left small]
    refine proceed (collect_iff ok i n 1) ?_
    intro cs
    refine proceed (get_iff ok i RegExpUnit.groupsKey) ?_
    exact fun _ => Implements.done _
  rw [ite_eq_right small,ite_eq_right small]
  exact Implements.blocked _

def extract (m : Methods S Q R) (ops : RegExpExec.Ops S) (budget size i : Nat) :=
  next (number m ops i Assign.lengthKey) fun len =>
  next (get m ops i RegExpExec.zeroKey) fun value =>
  next (PatternActions.text m.conversion ops.strings value) fun matched =>
  next (number m ops i RegExpUnit.indexKey) fun idx =>
    fields m ops budget i (toLength (truncate len) - 1) matched (RegExpReplace.clamp size (truncate idx))

theorem extract_iff (ok : Models sys m ops) (budget size i) :
    Implements sys (extract m ops budget size i) (RegExpReplace.extract ops budget size i) := by
  intro h out t
  rw [extract,RegExpReplace.extract]
  refine proceed (number_iff ok i Assign.lengthKey) ?_
  intro len
  refine proceed (get_iff ok i RegExpExec.zeroKey) ?_
  intro value
  refine proceed (PatternActions.text_iff (ops := ops.strings) ok.conversion value) ?_
  intro matched
  exact proceed (number_iff ok i RegExpUnit.indexKey) fun idx =>
    fields_iff ok budget i _ matched _

end JsProof.Flow.ReplacementSchedule
