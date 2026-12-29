import Test262JSONForwardReplaceRun

/-! Each block is checked on its entire domain. The bounded replay
adapter can prove the check in slices. None of the bounds change the
accepted claim, and dropping a job cannot establish it. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONForwardReplace
open JSONForwardInputs (Capture setup ready Ready drained)
open JSONForwardEffects (Input)

abbrev Job := Block × Input

def schedule (base : Capture) : List Block → List Job
  | [] => []
  | q::tail => (arguments base q).map (fun x => (q,x)) ++ schedule base tail

theorem scheduled {base : Capture} {q arg} {xs : List Block} (block : q ∈ xs) (input : arg ∈ arguments base q) :
    (q,arg) ∈ schedule base xs := by
  induction xs with
  | nil => cases block
  | cons b tail ih =>
    rw [schedule]
    cases block with
    | head =>
      apply List.mem_append_left
      generalize arguments base q = vs at input ⊢
      induction input with
      | head => exact .head _
      | tail _ _ prev => exact .tail _ prev
    | tail _ earlier => exact List.mem_append_right _ (ih earlier)

def accepts (base : Capture) (job : Job) := (applyOne base job.2 job.1).isSome

def check (p : Program) : Bool :=
  let base := setup p.replacements
  ready base && (schedule base p.blocks).all (accepts base)

def Verified (p : Program) : Prop :=
  let base := setup p.replacements
  Ready base ∧ ∀ q ∈ p.blocks, ∀ x ∈ arguments base q, Ran base x q

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨init,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨drained init,?_⟩
  intro q member x input
  have yes := (Values.checked_all _ _).mp all _ (scheduled member input)
  change (applyOne _ x q).isSome = true at yes
  apply ran
  cases step : applyOne (setup p.replacements) x q with
  | none => rw [step] at yes; cases yes
  | some result => cases result; rfl

def entry (base : Capture) : List Job → Bool
  | [] => true
  | j :: _ => accepts base j

theorem checked_cons {base : Capture} {xs : List Job}
    (yes : entry base xs = true) (tail : xs.tail.all (accepts base) = true) :
    xs.all (accepts base) = true := by
  cases xs with
  | nil => rfl
  | cons j js => exact Bool.and_eq_true_iff.mpr ⟨yes,tail⟩

theorem checked {p : Program} (init : ready (setup p.replacements) = true)
    (works : (schedule (setup p.replacements) p.blocks).all (accepts (setup p.replacements)) = true) :
    check p = true := Bool.and_eq_true_iff.mpr ⟨init,works⟩

end JsProof.Test262.JSONForwardReplace
