import FlowForOfGenerator
import FlowLinearRecord
import Test262ForOfResultValue

/-!
Coerce only done. Its read is always logged for an object. A true result
terminates before value access, even if that access could block or change
the event history. A primitive result fails before both reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResultComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Exit Pull Scalar Final Fault)
open ForOf.ResultAccess (Access Operand Event Shape Slot Base flag)


abbrev History := List Event

def prop {A : Type} (log : Access → Event) (located : Access × A) : Code History A :=
  (Record.emit (log located.1)).bind fun _ => .done located.2

def readFields (done : Code History Operand) (value : Code History Scalar) : Code History Pull :=
  done.bind fun test => if test.truth then .done .done
    else value.bind fun v => .done (.item v)

theorem skips_value {done : Code History Operand} {d : Operand} {s t : History}
    (ran : Trace done s d t) (truth : d.truth = true) (value : Code History Scalar) :
    Trace (readFields done value) s .done t := by
  rw [Trace,trace_iff,readFields,sequence,trace_iff.mp ran]
  dsimp only [Bind.bind,Option.bind]
  rw [ite_eq_left truth];rfl

def inspect (d : Access × Operand) (x : Access × Scalar) :=
  readFields (prop .done d) (prop .value x)

theorem inspect_eq (d : Access × Operand) (x : Access × Scalar) (s : History) :
    effect (inspect d x) s =
      some ((ForOf.ResultAccess.project d.1 d.2 x).1,
        s ++ (ForOf.ResultAccess.project d.1 d.2 x).2) := by
  rw [inspect,readFields,sequence,ForOf.ResultAccess.project]
  dsimp only [Bind.bind,Option.bind,prop,Record.emit,Flow.Plan.bind,effect]
  cases d.2.truth with
  | true => rfl
  | false =>
    change some (Pull.item x.2,(s ++ [Event.done d.1]) ++ [Event.value x.1]) = _
    rw [List.append_assoc];rfl

def extract : Shape → Code History Pull
  | .primitive _ => .done (.failed .typeError)
  | .ordinary d x => inspect (d.get (.primitive (.scalar .undef))) (x.get .undef)
  | .regex => inspect (.inherited,.primitive (.scalar .undef)) (.inherited,.undef)
  | .proxy done value _ => inspect (.trap,flag done) (.trap,value)

theorem extract_eq (shape : Shape) (s : History) :
    effect (extract shape) s =
      some ((ForOf.ResultAccess.extract shape).1,s ++ (ForOf.ResultAccess.extract shape).2) := by
  cases shape with
  | primitive => rw [ForOf.ResultAccess.extract];dsimp only;rw [List.append_nil];rfl
  | _ => rw [extract,inspect_eq];rfl

def missing (available : Base → Bool) (head : ForOf.ResultAccess.Head) : Query.Op Fault :=
  match head.base with
  | .throws => .done .typeError
  | proto => .read fun _ => if available proto then .blocked "iterator is available"
    else .done .typeError

theorem missing_eq (available : Base → Bool) (head : ForOf.ResultAccess.Head) :
    Query.eval (missing available head) = ForOf.ResultAccess.getIterator available head := by
  unfold missing ForOf.ResultAccess.getIterator
  cases head.base with
  | throws => rfl
  | _ => dsimp only [Query.eval,effect];split <;> rfl

end JsProof.Test262.ForOfResultComposition
