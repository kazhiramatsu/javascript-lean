import Test262ModuleOverlapVisit
import Test262ModuleScheduleRun

/-!
A completed shared child removes the last pending dependency of
each of two parents. Their notification order is immaterial to
execution. They must run in their original global evaluation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleOverlap
open Values
open ModuleAncestors (Names State Graph collect Gathers sequence member member_iff)

theorem by_rank {g : Graph} {s t : State} {work gate a b}
    (ranks : g.order = [gate,a,b]) (release : Gathers g s work t)
    (noneReady : s.ready = []) (self : s.pending gate = 0)
    (left : s.pending a ≠ 0) (right : s.pending b ≠ 0)
    (doneA : t.pending a = 0) (doneB : t.pending b = 0) :
    sequence g t = [a,b] := by
  have excluded : member gate t.ready = false := by
    cases h : member gate t.ready with
    | false => rfl
    | true =>
      cases (release.ready gate).mp (member_iff.mp h) with
      | inl old => rw [noneReady] at old; cases old
      | inr now => exact False.elim (now.1 self)
  have readyA := member_iff.mpr ((release.ready a).mpr (.inr ⟨left,doneA⟩))
  have readyB := member_iff.mpr ((release.ready b).mpr (.inr ⟨right,doneB⟩))
  rw [sequence,ranks]
  simp only [List.filter_cons,excluded,Bool.false_eq_true,ite_false,readyA,readyB,
    ite_true,List.filter_nil]

def graph (p : Program) (s : Stages) := s.right.graph p.code

def release (p : Program) (l : Layout) (s : Stages) :=
  collect (graph p s) ((p.code.length+1)^2+1) s.right.waiting ((graph p s).parents l.gate)

def ready (p : Program) (l : Layout) (s : Stages) (t : State) :=
  decide (s.right.waiting.pending l.gate = 0 ∧
    s.right.waiting.pending p.root.left = 1 ∧ s.right.waiting.pending p.root.right = 1 ∧
    t.pending p.root.left = 0 ∧ t.pending p.root.right = 0)

structure Released (p : Program) (l : Layout) (s : Stages) (t : State) : Prop where
  ranks : Progress p l s
  step : Gathers (graph p s) s.right.waiting ((graph p s).parents l.gate) t
  counts : s.right.waiting.pending l.gate = 0 ∧
    s.right.waiting.pending p.root.left = 1 ∧ s.right.waiting.pending p.root.right = 1 ∧
    t.pending p.root.left = 0 ∧ t.pending p.root.right = 0

theorem Released.ordered {p l s t} (r : Released p l s t) :
    sequence (graph p s) t = [p.root.left,p.root.right] := by
  obtain ⟨self,a,b,x,y⟩ := r.counts
  exact by_rank r.ranks.rank r.step rfl self (by rw [a]; decide) (by rw [b]; decide) x y

theorem Released.all_turns {p l s t} (r : Released p l s t) {v u}
    (walk : Traversals p v)
    (step : Gathers (graph p v) v.right.waiting ((graph p v).parents l.gate) u) :
    sequence (graph p v) u = [p.root.left,p.root.right] := by
  cases r.ranks.steps.unique walk
  cases r.step.unique step
  exact r.ordered

def write (p : Program) (log : ModuleSchedule.Log) (name : String) : Option ModuleSchedule.Log := do
  let .write _ _ label ← p.children.lookup name | none
  ModuleSchedule.apply log (.push label)

def events (p : Program) (xs : Names) : Option ModuleSchedule.Log :=
  xs.foldlM (write p) {entries := some []}

theorem Linked.effects {p l} (h : Linked p l) :
    events p [p.root.left,p.root.right] = some {entries := some [.text l.first,.text l.second]} := by
  have left : write p {entries := some []} p.root.left = some {entries := some [.text l.first]} := by
    unfold write
    rw [h.shared.1]
    rfl
  have right : write p {entries := some [.text l.first]} p.root.right =
      some {entries := some [.text l.first,.text l.second]} := by
    unfold write
    rw [h.shared.2.1]
    rfl
  change (write p {entries := some []} p.root.left).bind
    (fun v => (write p v p.root.right).bind some) = _
  rw [left]
  change (write p {entries := some [.text l.first]} p.root.right).bind some = _
  rw [right]
  rfl

end JsProof.Test262.ModuleOverlap
