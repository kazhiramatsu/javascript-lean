import ObjectPostTestBounded

/-! Checkpoints for post-test loops carry the remaining budget
and the stop value, if any. A checked prefix cannot be followed by
a replay that grants additional fuel or runs a body after exit. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.PostTest.Piece
variable {σ α : Type}

structure Frame (σ α : Type) where
  state : σ
  fuel : Nat
  stop : Option α

def finish (step : Step σ α) (x : Frame σ α) :=
  match x.stop with
  | some a => some (a,x.state)
  | none => run step x.fuel x.state

def advance (step : Step σ α) : Frame σ α → Option (Frame σ α)
  | ⟨s,n+1,none⟩ => do
    let (a,t) ← step s
    return ⟨t,n,match a with | .exit v => some v | .again => none⟩
  | ⟨_,0,none⟩ => none
  | x => some x

def chunk (step : Step σ α) : Nat → Frame σ α → Option (Frame σ α)
  | 0,x => some x
  | k+1,x => do chunk step k (← advance step x)

theorem same (step : Step σ α) (x : Frame σ α) :
    (advance step x).bind (finish step) = finish step x := by
  obtain ⟨s,n,done⟩ := x
  cases done with
  | some => cases n <;> rfl
  | none =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [advance,finish,run]
      cases step s with
      | none => rfl
      | some p => cases p with | mk a t => cases a <;> rfl

theorem contiguous (step : Step σ α) (k : Nat) (x : Frame σ α) :
    (chunk step k x).bind (finish step) = finish step x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [chunk,← same step x]
    cases advance step x with
    | none => rfl
    | some y => exact ih y

theorem resume {step : Step σ α} (hit : chunk step k x = some y) :
    finish step x = finish step y := by rw [← contiguous step k x,hit];rfl

theorem completed {step : Step σ α} (hit : chunk step k ⟨h,n,none⟩ = some ⟨t,m,some a⟩) :
    run step n h = some (a,t) := resume hit

end JsProof.Objects.PostTest.Piece
