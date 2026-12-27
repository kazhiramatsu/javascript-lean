import Test262ArgumentDefaultsBody

/-!
Parameter assignments leave the entire object store untouched. Indexed
writes leave every local binding and arguments.length untouched. Successful
assertions identify the actual evaluated value, including signed zero and NaN.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

open DescriptorScripts (eval bindName)

theorem eval_right {h v x n} (ok : eval h (right v) = some (.normal x,n)) :
    x = constant v ∧ n = h := by
  change some (Objects.Completion.normal (constant v),h) = some (.normal x,n) at ok
  cases ok
  exact ⟨rfl,rfl⟩

theorem compared {strict m lhs v n}
    (step : ArgumentScripts.Transition strict false m (.same false lhs (right v)) n)
    (independent : m.links = []) : eval m.heap lhs = some (.normal (constant v),n.heap) := by
  have rule := (ordinary step independent).1
  rw [DescriptorScripts.StatementRule] at rule
  obtain ⟨a,mid,b,left,rightValue,same⟩ := rule
  change a = b at same
  obtain ⟨rfl,vheap⟩ := eval_right rightValue
  rw [same,← vheap] at left
  exact left

theorem assigned {strict m x v n}
    (step : ArgumentScripts.Transition strict false m (.assign x (right v)) n)
    (independent : m.links = []) : n.heap = bindName m.heap x (constant v) := by
  have rule := (ordinary step independent).1
  rw [DescriptorScripts.StatementRule] at rule
  obtain ⟨_,val,mid,_,rightValue,wrote⟩ := rule
  obtain ⟨rfl,rfl⟩ := eval_right rightValue
  exact wrote

theorem Step.assertion {strict m lhs v n}
    (step : Step strict m (.check lhs v) n) (independent : m.links = []) :
    eval m.heap lhs.expr = some (.normal (constant v),n.heap) :=
  compared step.moved independent

theorem Step.parameter {strict m x v n}
    (step : Step strict m (.set (.localRef x) v) n) (independent : m.links = []) :
    n.heap = bindName m.heap x (constant v) ∧ ∀ key, slot n key = slot m key := by
  have changed := assigned (v := v) (x := x) step.moved independent
  refine ⟨changed,?_⟩
  intro key
  rw [slot,slot,changed,step.moved.identity]
  rfl

theorem Step.index {strict m i v n} (step : Step strict m (.set (.argument (.index i)) v) n) :
    (∀ x, DescriptorScripts.lookup n.heap x = DescriptorScripts.lookup m.heap x) ∧
    slot n Assign.lengthKey = slot m Assign.lengthKey ∧
    slot n (Assign.indexKey i) = some (.fresh (constant v)) := by
  have checked := step.verified
  rw [Command.checked] at checked
  obtain ⟨same,stable,wrote⟩ := of_decide_eq_true checked
  refine ⟨?_,stable,wrote⟩
  intro x
  unfold DescriptorScripts.lookup
  rw [same]

theorem no_links {strict m cmd n} (step : ArgumentScripts.Transition strict false m cmd n)
    (independent : m.links = []) : n.links = [] := by
  cases found : n.links with
  | nil => rfl
  | cons l ls =>
    have read : l ∈ n.links := by rw [found]; exact .head _
    have old := step.no_new_links read
    rw [independent] at old
    cases old
end JsProof.Test262.ArgumentDefaults
