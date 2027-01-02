import FlowArrayFromStep

/-! The bounded profile and the unbounded derivation use the same loop.
An insufficient frame budget blocks without producing a JS completion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FromPlan
open Linear (Code effect machine sequence)
open Objects (Heap ObjectId)
open Objects.Iteration
open Objects.Iteration.ArrayFrom (Context Ops Operation Action Frame End Phase)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {ctx : Context}
  {p q : Frame} {out : End S} {fuel : Nat}

variable {port : Port S}

def drive (port : Port S) (ctx : Context) (ops : Ops S) :
    Nat → Frame → Code (Heap S) (Phase × Objects.Completion Objects.Value)
  | 0,_ => .blocked "frame budget exhausted"
  | n+1,current => match ArrayFrom.stopped current with
    | some stop => .done stop
    | none => (tick port ctx ops current).bind (drive port ctx ops n)

def Bounded (port : Port S) (ctx : Context) (ops : Ops S)
    (n : Nat) (h : Heap S) (p : Frame) (out : End S) :=
  VM.Trace Linear.expansion (VM.start (drive port ctx ops n p) h)
    (VM.start (.done (out.phase,out.status)) out.heap)

def Execution (port : Port S) (ctx : Context) (ops : Ops S)
    (h : Heap S) (p : Frame) (out : End S) :=
  ∃ n, Bounded port ctx ops n h p out

theorem bounded_iff (ok : Models port ops) :
    Bounded port ctx ops fuel h p out ↔ ArrayFrom.run ctx ops fuel h p = some out := by
  rw [Bounded,Linear.trace_iff]
  induction fuel generalizing h p with
  | zero => rw [drive,effect,ArrayFrom.run]; constructor <;> intro eq <;> cases eq
  | succ n ih =>
    rw [drive,ArrayFrom.run]
    cases ArrayFrom.stopped p with
    | some stop =>
      obtain ⟨phase,status⟩ := stop
      cases out
      constructor <;> intro hit <;> cases hit <;> rfl
    | none =>
      dsimp only
      rw [sequence,tick_effect ok]
      cases ArrayFrom.tick ctx ops h p with
      | none => constructor <;> intro eq <;> cases eq
      | some pair => exact ih

theorem execution_iff (ok : Models port ops) :
    Execution port ctx ops h p out ↔ ArrayFrom.Runs ctx ops h p out := by
  constructor
  · exact fun ⟨_,bounded⟩ => ArrayFrom.sound ((bounded_iff ok).mp bounded)
  · intro steps
    obtain ⟨n,all⟩ := steps.complete
    exact ⟨n,(bounded_iff ok).mpr (all n (Nat.le_refl _))⟩

theorem unique (ok : Models port ops) {other : End S}
    (a : Execution port ctx ops h p out) (b : Execution port ctx ops h p other) :
    out = other :=
  ((execution_iff ok).mp a).unique ((execution_iff ok).mp b)

end JsProof.Flow.FromPlan
