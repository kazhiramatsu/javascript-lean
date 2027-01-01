import FlowBufferBuildFile
import FlowLinearQuery
import Test262BufferLimit

/-!
Evaluate each large expression first. Its binary64 result becomes
either the length argument or the maxByteLength field. The host can
explicitly reject, admit, or leave the allocation unspecified.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferLimitComposition
open Values Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferLimit
open BufferBuildComposition (construct validate)
variable {h : Host} {m : Amount} {p : BufferLimit.Program} {strict : Bool}
  {out : Step Fresh} {results : List (Step Fresh)}


def operands (p : BufferLimit.Program) (m : Amount) : Code Unit Request :=
  fetch m.evaluate fun number =>
    if p.option then
      .done ⟨p.shared,.intrinsic,.primitive (.number (.ofNat 0)),
        .field (.primitive (.number number))⟩
    else .done ⟨p.shared,.intrinsic,.primitive (.number number),.omitted⟩

theorem operands_eq (p : BufferLimit.Program) (m : Amount) :
    Query.eval (operands p m) = some (p.request m) := by
  rw [operands,m.exact,Program.request]
  cases p.option <;> rfl

def request (h : Host) (p : BufferLimit.Program) (m : Amount) : Code Unit (Step Fresh) :=
  (operands p m).bind (BufferBuildComposition.receiptOf h)

theorem request_eq (h : Host) (p : BufferLimit.Program) (m : Amount) :
    Query.eval (request h p m) = create h (p.request m) := by
  rw [request,Query.bind,operands_eq]
  exact (Query.run _ _).trans (BufferBuildComposition.create_eq ..)

theorem created : Sample.Seen (request h p m) out ↔ Created h (p.request m) out := by
  rw [Sample.Seen,Query.trace,request_eq,create_iff]

theorem unknown (missing : need h p m = none) : ¬ Sample.Seen (request h p m) out := by
  rw [Sample.Seen,Query.trace,request_eq,BufferLimit.unknown _ _ _ missing]
  intro bad;cases bad

theorem admitted : Sample.Seen (request h p m) (.ok (fresh p m),reached p m) ↔
    need h p m = some true :=
  created.trans (success_iff ..)

def trial (h : Host) (p : BufferLimit.Program) (m : Amount) : Code Unit (Step Fresh) :=
  Sample.retain (request h p m) (validate (.error .range))

theorem checked : Sample.Seen (trial h p m) out ↔
    need h p m = some false ∧ out = refused p m :=
  Sample.retain_iff.trans ((and_congr created BufferBuildComposition.validates).trans
    (assertion_iff p m h out))

theorem unsupported (missing : need h p m = none) : ¬ Sample.Seen (trial h p m) out := by
  intro done
  cases missing.symm.trans (checked.mp done).1

end JsProof.Test262.BufferLimitComposition
