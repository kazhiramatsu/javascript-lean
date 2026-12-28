import Test262AsyncGeneratorDrainTrace

/-!
A return occupies the head until it is completed. This holds for an
arbitrary finite sequence of reentrant calls both during synchronous
resolution and after subscription. No subsequent request is delivered
while that head is pending.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorRequests (Record)

theorem waiting (i : Nat) (v : Async.Value) (front rear extra : List Request)
    (p : Option Nat) :
    run ⟨.waiting i v front rear,p⟩ (extra.map Input.call) =
      some (⟨.waiting i v front (extra.reverse ++ rear),p⟩,[]) := by
  induction extra generalizing rear with
  | nil => rfl
  | cons r xs ih =>
    rw [List.map_cons,run,List.reverse_cons,List.append_assoc]
    change (do
      let (u,more) ← run ⟨.waiting i v front (r::rear),p⟩ (xs.map Input.call)
      pure (u,[] ++ more)) = _
    rw [ih]
    rfl

theorem reentrant (i : Nat) (v : Async.Value) (rest extra : List Request) (p : Option Nat) :
    Trace ⟨.leave i v :: rest,p⟩ (extra.map Input.call)
      ⟨.leave i v :: (rest ++ extra),p⟩ [] := by
  let s : State := ⟨.waiting i v rest [],p⟩
  have valid : s.Valid := fun e => by cases e
  have h := (run_sound valid (waiting i v rest [] extra p)).2
  dsimp only [s,State.view,Queue.contents] at h
  rw [List.reverse_nil,List.append_nil,List.append_nil,List.reverse_reverse] at h
  exact h

theorem abrupt (i : Nat) (v e : Async.Value) (front rear : List Request) :
    step ⟨.waiting i v front rear,none⟩ (.abrupt i e) =
      some (runDrain front rear [(i,.reject e)]) := by
  unfold step
  dsimp only
  rw [AsyncEdge.allowed ⟨rfl,rfl⟩]
  rfl

theorem subscribe (i : Nat) (v : Async.Value) (front rear : List Request) (p : Nat) :
    step ⟨.waiting i v front rear,none⟩ (.register i p) =
      some (⟨.waiting i v front rear,some p⟩,[]) := by
  unfold step
  dsimp only
  rw [AsyncEdge.allowed ⟨rfl,rfl⟩]
  rfl

theorem release (i : Nat) (v : Async.Value) (front rear : List Request)
    (p : Nat) (r : Outcome) :
    step ⟨.waiting i v front rear,some p⟩ (.resume i p r) =
      some (runDrain front rear [(i,result r)]) := by
  unfold step
  dsimp only
  rw [AsyncEdge.allowed ⟨rfl,rfl⟩]
  rfl

theorem resume_only_head {s t rs i p r} (ok : step s (.resume i p r) = some (t,rs)) :
    ∃ v front rear, s = ⟨.waiting i v front rear,some p⟩ ∧
      ∃ out, rs = (i,result r) :: out ∧ Drain (front ++ rear.reverse) out t.queue.contents := by
  obtain ⟨q,sub⟩ := s
  cases q with
  | idle => cases ok
  | waiting j v front rear =>
    unfold step at ok
    dsimp only at ok
    obtain ⟨_,guarded,h⟩ := AsyncEdge.bind_some ok
    obtain ⟨eq,ready⟩ := AsyncEdge.guard_true guarded
    change sub = some p at ready
    subst sub
    subst j
    obtain ⟨_,out,eq,k⟩ := runDrain_spec (Option.some.inj h)
    exact ⟨v,front,rear,rfl,out,eq,k⟩

theorem stale {s t rs i p r} (ok : step s (.resume i p r) = some (t,rs))
    (different : s.subscribed ≠ some p) : False := by
  obtain ⟨_,_,_,rfl,_⟩ := resume_only_head ok
  exact different rfl

end JsProof.Test262.AsyncGeneratorDrain
