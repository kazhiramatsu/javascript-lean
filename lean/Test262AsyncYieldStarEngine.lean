import Test262AsyncYieldStarDispatch

/-!
The shared reaction engine removes one job from the head. A single direct-enqueue operation extends the common promise commands. Its preservation law does not assume a fresh fulfilled promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
open AsyncEdge (bind_some)

def enqueue (s : Tasks) (cap id fn index : Nat) : Tasks :=
  {s with queue := s.queue ++ [(.assimilate cap id fn index,Async.unitResult)]}

def Op.apply (s : Tasks) : Op → Option Tasks
  | .alloc => some s.alloc
  | .settle id outcome => s.settle id outcome
  | .on id tag => s.subscribe id tag
  | .post cap id fn index => some (enqueue s cap id fn index)

def issue (s : Tasks) : List Op → Option Tasks
  | [] => some s
  | op :: ops => do issue (← op.apply s) ops

def send (s : Tasks) (out : Transition) : Option World := do
  let (data,ops) ← out
  return ⟨data,← issue s ops⟩

def Program.launch (p : Program) := send {} (initial p)

def Program.engine (p : Program) : Reactions.Engine World Job :=
  ⟨fun w => w.tasks.queue,AsyncEdge.pop,
    fun w j => send w.tasks (dispatch p w.tasks.fresh w.data j)⟩

def Program.replay (p : Program) (fuel : Nat) : Option World := do
  p.engine.run (← p.launch) fuel

theorem posted (s : Tasks) (cap id fn index : Nat) :
    Async.Local s (enqueue s cap id fn index) :=
  ⟨[(Tag.assimilate cap id fn index,Async.unitResult)],rfl,
    Async.Change.unchanged (Nat.le_refl _) (fun _ _ => rfl)⟩

theorem issued {s t : Tasks} {ops} (h : issue s ops = some t) : Async.Local s t := by
  induction ops generalizing s with
  | nil => cases h; exact Async.Local.refl _
  | cons op ops ih =>
    rw [issue] at h
    obtain ⟨u,action,rest⟩ := bind_some h
    have step : Async.Local s u := by
      cases op with
      | alloc => cases action; exact Async.Local.alloc _
      | settle => exact Async.Local.settle action
      | on => exact Async.Local.subscribe action
      | post => cases action; exact posted _ _ _ _ _
    exact step.trans (ih rest)

theorem sent {s : Tasks} {out : Transition} {t : World} (h : send s out = some t) :
    (∃ ops, out = some (t.data,ops)) ∧ Async.Local s t.tasks := by
  unfold send at h
  obtain ⟨⟨d,ops⟩,next,h⟩ := bind_some h
  obtain ⟨_,done,h⟩ := bind_some h
  cases h
  exact ⟨⟨ops,next⟩,issued done⟩

end JsProof.Test262.AsyncYieldStar
