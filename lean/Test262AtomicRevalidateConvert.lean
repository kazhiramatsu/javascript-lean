import Test262AtomicRevalidateState

/-!
Evaluation order matters. The old length is observed before ToIndex invokes the resizing method. String operands are converted next. Revalidation alone uses the new capacity. A successful operation still needs an independently justified complete byte span.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRevalidate
open Objects.TypedArrays (Element View Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)
open AtomicCell (Step Call Log)
open TypedArrayResize (format reallocate ZeroBlock)
open TypedArrayStates (bufferId)
open TypedArraySetup (Extent)

structure Program where
  op : AtomicAccess.Op
  args : List Text
  deriving Lean.ToExpr, Repr

def operands : AtomicAccess.Op → List Text
  | .load => []
  | .compareExchange => [ascii "10",ascii "0"]
  | .bxor => [ascii "0"]
  | _ => [ascii "10"]

def Program.shape (p : Program) :=
  !p.op.waitable && decide (p.args = operands p.op)

def scalar (e : Element) (s : Text) : Option AtomicCell.Scalar := do
  if (format e).big then
    pure (.big (← BigIntText.parse s))
  else
    let n ← NumericText.toNumber s
    pure (.number (Objects.DataViews.integral n))

theorem payloads :
    BigIntText.parse (ascii "0") = some 0 ∧ BigIntText.parse (ascii "10") = some 10 ∧
    NumericText.toNumber (ascii "0") = some .posZero ∧
    NumericText.toNumber (ascii "10") = some (.ofNat 10) :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

def convert (e : Element) : List Text → Option (List AtomicCell.Scalar)
  | [] => some []
  | s::ss => do pure ((← scalar e s) :: (← convert e ss))

def Program.operation (p : Program) (e : Element) : Option Step := do
  let args ← convert e p.args
  let step ← AtomicCell.applyOp p.op args
  guard (step.operation = p.op)
  pure step

theorem selected (ok : Program.operation p e = some step) :
    ∃ args, convert e p.args = some args ∧ AtomicCell.applyOp p.op args = some step ∧
      step.operation = p.op := by
  obtain ⟨args,seen,tail⟩ := unpack ok
  obtain ⟨s,applyOp,rest⟩ := unpack tail
  obtain ⟨_,guarded,done⟩ := unpack rest
  cases done
  by_cases equal : step.operation = p.op
  · exact ⟨args,seen,applyOp,equal⟩
  · rw [guard,ite_eq_right equal] at guarded
    cases guarded

structure Checkpoint where
  loc : Location
  step : Step
  result : Check
  state : Effects

/-- These inputs use only the two numeric strings validated by the
reader. Unsupported values never become simulated JS exceptions. -/
def Program.probe (p : Program) (r : Revision) (q : Stage) (e : Element) (n : Nat) :
    Option Checkpoint :=
  match AtomicAccess.access p.op ⟨some (q.record e),false⟩ (q.valueOf e)
      ⟨q.extent e.bytes,n⟩ with
  | (.error _,_) => none
  | (.ok loc,s) => do
    let step ← p.operation e
    let result := gate r loc.record.view loc.offset s.capacity.bytes
    pure ⟨loc,step,result,s⟩

theorem stage_check (valid : AtomicCell.lane e = true) (ok : Program.operation p e = some step)
    (q : Stage) (r : Revision) (n : Nat) :
    p.probe r q e n = some ⟨q.location e,step,gate r (q.view e) (q.address e.bytes) (q.after e.bytes),
      ⟨q.resized e.bytes,n+1⟩⟩ := by
  obtain ⟨_,_,_,op⟩ := selected ok
  have hit := Stage.accessed q step valid n
  rw [op] at hit
  rw [Program.probe,hit]
  exact repack ok rfl

theorem stage_success (valid : AtomicCell.lane e = true) (ok : Program.operation p e = some step)
    (q : Stage) (n : Nat) :
    p.probe .draft q e n = some ⟨q.location e,step,q.expected,⟨q.resized e.bytes,n+1⟩⟩ := by
  rw [stage_check valid ok,Stage.outcome]

theorem published_gap (valid : AtomicCell.lane e = true) (ok : Program.operation p e = some step)
    (wide : 1 < e.bytes) :
    p.probe .published .second e 0 = some ⟨Stage.second.location e,step,.proceed,
      ⟨Stage.second.resized e.bytes,1⟩⟩ ∧
    p.probe .draft .second e 0 = some ⟨Stage.second.location e,step,.error .rangeError,
      ⟨Stage.second.resized e.bytes,1⟩⟩ ∧
    Stage.second.after e.bytes < Stage.second.address e.bytes + e.bytes := by
  obtain ⟨early,_,gap,_⟩ := Stage.disagrees e wide
  exact ⟨by rw [stage_check valid ok,early],stage_success valid ok .second 0,gap⟩

end JsProof.Test262.AtomicRevalidate
