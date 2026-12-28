import Test262RegExpExecArgumentsCall

/-! Reads of length and index 0 use the captured arguments object.
The final count comes from the actual tick history. Expected values
have no role in the call, the result wrapper or the arguments setup. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpExecArguments
open Objects
open Values (Text Datum)
open StringScripts (World getter)
open RegExpActions

structure Row where
  arg : Option Text
  identity : Bool
  done : Bool
  length : Datum
  entry : Option Text
  count : Datum
  deriving Lean.ToExpr

def Row.value (x : Row) (v : Objects.Value) : Option ObjectId :=
  match v with
  | .object i => if x.identity then some i else none
  | _ => none

def read (h : World) (i : ObjectId) (k : Key) (want : Datum) :=
  match StringMutation.read h i k with
  | some (.primitive d,_) => Harness.same d want
  | _ => false

def Saw (h : World) (i : ObjectId) (k : Key) (want : Datum) :=
  ∃ d, Get getter h i k (.object i) 3 (.normal (.primitive d),h) ∧
    Harness.same d want = true

theorem saw (ok : read h i k want = true) : Saw h i k want := by
  unfold read at ok
  split at ok
  next d t hit =>
    have frame := RegExpExecReuse.preserved hit
    subst t
    exact ⟨d,StringMutation.read_iff.mp hit,ok⟩
  next => cases ok

def counted (h : World) (name : String) (want : Datum) :=
  match h.extra.read name with
  | some (.primitive d) => Harness.same d want
  | _ => false

def inspect (s : Text) (b : Slots) (x : Row) (v : Objects.Value) (r : Reply) :=
  match r.heap.extra.read b.args with
  | some (.object i) =>
    ((r.check (x.value v) x.done && read r.heap i Assign.lengthKey x.length) &&
      read r.heap i RegExpExec.zeroKey (.text (x.entry.getD s))) &&
      counted r.heap b.count x.count
  | _ => false

structure Inspected (s : Text) (b : Slots) (x : Row) (v : Objects.Value) (r : Reply) : Prop where
  result : Observed r (x.value v) x.done
  actuals : ∃ i, r.heap.extra.read b.args = some (.object i) ∧
    Saw r.heap i Assign.lengthKey x.length ∧
    Saw r.heap i RegExpExec.zeroKey (.text (x.entry.getD s))
  calls : ∃ d, r.heap.extra.read b.count = some (.primitive d) ∧
    Harness.same d x.count = true

theorem inspected (step : Returned op input phase h r)
    (ok : inspect s b x v r = true) : Inspected s b x v r := by
  unfold inspect at ok
  split at ok
  next i hit =>
    obtain ⟨before,count⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨first,index⟩ := Bool.and_eq_true_iff.mp before
    obtain ⟨value,size⟩ := Bool.and_eq_true_iff.mp first
    refine ⟨step.observed value,⟨i,hit,saw size,saw index⟩,?_⟩
    unfold counted at count
    split at count
    next d eq => exact ⟨d,eq,count⟩
    next => cases count
  next => cases ok

end JsProof.Test262.RegExpExecArguments
