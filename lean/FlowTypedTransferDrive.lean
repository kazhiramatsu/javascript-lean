import FlowTypedTransferPort

/-! A bounded VM trace includes the precise failing phase, returned
JavaScript completion and final heap. Exhausting the budget is distinct
from any JavaScript abrupt result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedTransfer
open Linear (Code effect machine emit fetch sequence)
open Objects (ObjectId Key Heap)
open Objects.TypedArrays.Transfer (Context Frame End Phase Status Ops Operation Action)
open Objects.TypedArrays
open Test262.TypedIntrinsic (read read_iff dispatch dispatches)
variable {S A : Type} {h t : Heap S} {ops : Ops S}
  {ctx : Context} {p q : Frame} {out : End S} {i : ObjectId} {fuel : Nat}
variable {port : Port S}

def drive (port : Port S) (ctx : Context) (ops : Ops S) :
    Nat → Frame → Code (Heap S) (Phase × Status)
  | 0,_ => .blocked "transfer frame budget exhausted"
  | n+1,current =>
    match Transfer.stopped current with
    | some stop => .done stop
    | none => (tick port ctx ops current).bind (drive port ctx ops n)

def Bounded (port : Port S) (ctx : Context) (ops : Ops S)
    (fuel : Nat) (h : Heap S) (p : Frame) (out : End S) :=
  VM.Trace Linear.expansion (VM.start (drive port ctx ops fuel p) h)
    (VM.start (.done (out.phase,out.status)) out.heap)

theorem bounded_iff (ok : Models port ops) :
    Bounded port ctx ops fuel h p out ↔ Transfer.run ctx ops fuel h p = some out := by
  rw [Bounded,Linear.trace_iff]
  induction fuel generalizing h p with
  | zero => rw [drive,effect,Transfer.run]; constructor <;> intro eq <;> cases eq
  | succ n ih =>
    rw [drive,Transfer.run]
    cases Transfer.stopped p with
    | some stop =>
      obtain ⟨phase,status⟩ := stop
      cases out
      constructor <;> intro hit <;> cases hit <;> rfl
    | none =>
      dsimp only
      rw [sequence,tick_effect ok]
      cases Transfer.tick ctx ops h p with
      | none => constructor <;> intro eq <;> cases eq
      | some pair => exact ih

def Execution (port : Port S) (ctx : Context) (ops : Ops S)
    (h : Heap S) (p : Frame) (out : End S) :=
  ∃ n, Bounded port ctx ops n h p out

theorem execution_iff (ok : Models port ops) :
    Execution port ctx ops h p out ↔ Transfer.Runs ctx ops h p out := by
  constructor
  · exact fun ⟨_,ran⟩ => Transfer.sound ((bounded_iff ok).mp ran)
  · intro steps
    obtain ⟨n,all⟩ := steps.complete
    exact ⟨n,(bounded_iff ok).mpr (all n (Nat.le_refl _))⟩

theorem standard_iff :
    Execution (standard ops) ctx ops h p out ↔ Transfer.Runs ctx ops h p out :=
  execution_iff (standard_models ops)

theorem unique {other : End S} {alternate : Port S} (ok : Models port ops)
    (agrees : Models alternate ops) (one : Execution port ctx ops h p out)
    (two : Execution alternate ctx ops h p other) : out = other :=
  ((execution_iff ok).mp one).unique ((execution_iff agrees).mp two)

theorem split (ok : Models port ops) (first : Transfer.Step ctx ops h p t q) :
    Execution port ctx ops h p out ↔ Execution port ctx ops t q out := by
  rw [execution_iff ok,execution_iff ok]
  constructor
  · intro ran
    cases ran with
    | stop => cases first
    | next head tail =>
      cases Option.some.inj ((Transfer.tick_iff.mpr first).symm.trans (Transfer.tick_iff.mpr head))
      exact tail
  · exact fun tail => .next first tail

end JsProof.Flow.TypedTransfer
