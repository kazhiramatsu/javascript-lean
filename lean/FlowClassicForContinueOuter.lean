import FlowClassicForContinueInner
import Test262ClassicForContinueControl

/-!
Carry values from the push or postfix increment through continue. The
finally statement commits its own effects while a normal completion leaves
the pending transfer intact. Filtered iterations omit the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForContinueComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff finishAt finish_iff within within_iff)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Closure num)
open ClassicForContinue (Index Callback digits)
open Values (Datum)
variable {s t : World}
open ClassicForContinue (Mode labels outer outcome pushed odd)


def record : Code World Scalar := push fun s => .number s.i.cell.capture
def tag : Code World Scalar := push fun s => .marked s.i.cell.capture

def finalize (pending : Exit) (cleanup : Code World Exit) : Code World Exit :=
  cleanup.bind fun
    | .normal _ => .done pending
    | abrupt => .done abrupt

theorem finalize_iff {pending exit : Exit} {cleanup : Code World Exit} :
    Trace (finalize pending cleanup) s exit t ↔
      ∃ last, Trace cleanup s last t ∧ ClassicForContinue.finalize pending (last,t) = (exit,t) := by
  rw [finalize,bind_iff]
  constructor
  · rintro ⟨last,u,tr,done⟩
    cases last <;> obtain ⟨rfl,rfl⟩ := done_iff.mp done <;> exact ⟨_,tr,rfl⟩
  · rintro ⟨last,tr,eq⟩
    exact ⟨_,_,tr,by cases last <;> exact done_iff.mpr (Prod.mk.inj eq)⟩

def bump : Code World (Except Fault Unit) :=
  .read fun s => change s.i (s.i.value+1) saveI

def body : Mode → Code World Exit
  | .ordinary => record.bind fun v => .done (.next none (some v))
  | .labelled => record.bind fun v => .done (.next (some "label") (some v))
  | .bodyUpdate =>
    record.bind fun _ => .read fun s => bump.bind fun
      | .ok _ => .done (.next none (some (.num s.i.value)))
      | .error err => .done (.raised err)
  | .cleanup => record.bind fun v => finalize ((Exit.next none none).fill (some v))
      (tag.bind fun n => .done (.normal (some n)))
  | .filtered => .read fun s => if odd s then .done (.next none (some .undef))
      else record.bind fun v => .done (.normal (some v))
  | .conditional => record.bind fun _ => .read fun s =>
      if odd s then .done (.next none (some .undef)) else .done (.normal (some .undef))
  | .nested limit => statement limit

theorem body_eq (mode : Mode) (s : World) :
    effect (body mode) s = some (ClassicForContinue.body mode s) := by
  cases mode with
  | nested n => exact statement_eq n s
  | filtered =>
    rw [body,effect,ClassicForContinue.body]
    cases odd s with
    | true => rfl
    | false => rw [ite_eq_right Bool.false_ne_true,sequence,record,push_eq];rfl
  | conditional =>
    rw [body,sequence,record,push_eq,ClassicForContinue.body]
    change effect (if odd s then .done (Exit.next none (some .undef))
      else .done (.normal (some .undef))) (ClassicForContinue.save s) = _
    cases odd s <;> rfl
  | cleanup =>
    rw [body,sequence,record,push_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [finalize,sequence,sequence,tag,push_eq];rfl
  | _ => rw [body,sequence,record,push_eq];rfl

def loop (mode : Mode) (limit : Nat) : Actions World where
  init := .done (.ok ())
  copy := copy ClassicForContinue.State.i saveI
  test := .read fun s => .done (.ok (.primitive (.flag (decide (0 < limit-s.i.value)))))
  body := body mode
  increment := match mode with
    | .bodyUpdate => .done (.ok ())
    | _ => bump

theorem outer_model (mode : Mode) (limit : Nat) :
    Models (loop mode limit) (outer mode limit).loop := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,body_eq mode,?_⟩
  intro s; cases mode <;> rfl

theorem executed (mode : Mode) (limit : Nat) :
    Execution (loop mode limit) (labels mode) (limit+1) {} (outcome mode limit) :=
  (execution_iff (outer_model mode limit)).mpr (ClassicForContinue.executed mode limit).1

end JsProof.Test262.ClassicForContinueComposition
