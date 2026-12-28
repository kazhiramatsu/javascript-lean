import Test262ResourceTurnSetup

/-! The ordering theorem is parametric in all three labels.
The labels are appended by executed reaction jobs only. It also
records the three Promise.all indices and the final caller resumption. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
namespace JsProof.Test262.ResourceTurn
open Objects ResourceQueue
open Values (Text)

def observed (s : State) : Bool :=
  s.jobs.queue.isEmpty && s.jobs.unhandled.isEmpty &&
    match s.finished with
    | some (.fulfilled (.object _)) => true
    | _ => false

def ordered (m : Use) (a : Lane) (b : Text) (c : Lane) (expected : List Text) : Bool :=
  match schedule m a b c with
  | none => false
  | some s =>
    match run 12 s with
    | none => false
    | some t => observed t && decide (t.sequence = expected)

def Ordered (m : Use) (a : Lane) (b : Text) (c : Lane) (expected : List Text) :=
  ∃ s t, schedule m a b c = some s ∧ Drained s t ∧ observed t = true ∧ t.sequence = expected

theorem checked_order {m a b c expected} (ok : ordered m a b c expected = true) :
    Ordered m a b c expected := by
  unfold ordered at ok
  cases initial : schedule m a b c with
  | none => rw [initial] at ok; cases ok
  | some s =>
    simp only [initial] at ok
    cases result : run 12 s with
    | none => rw [result] at ok; cases ok
    | some t =>
      rw [result] at ok
      obtain ⟨done,order⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨s,t,initial,drained result,done,of_decide_eq_true order⟩

theorem balanced (m : Use) (a b c : Text) :
    ∃ s t, schedule m (left m a) b (left m c) = some s ∧
      run 12 s = some t ∧ observed t = true ∧ t.sequence = [a,b,c] ∧
      t.indices = [2,1,0] ∧ t.executed.length = (if m.wait then 10 else 7) := by
  cases m <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem extra_turn (m : Use) (wait : m.wait = true) (a b c : Text) :
    ∃ s t, schedule m ⟨false,a⟩ b ⟨false,c⟩ = some s ∧ run 12 s = some t ∧
      observed t = true ∧ t.sequence = [a,c,b] := by
  cases m with
  | absent => cases wait
  | nullish | undef => exact ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem skipped_turn (a b c : Text) :
    ∃ s t, schedule .absent ⟨true,a⟩ b ⟨true,c⟩ = some s ∧ run 12 s = some t ∧
      observed t = true ∧ t.sequence = [b,a,c] :=
  ⟨_,_,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ResourceTurn
