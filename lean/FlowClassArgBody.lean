import FlowClassArgEnter

/-! Retain the before and after frames for each write check. The
    descriptor plan runs first and carries its actual store into that check. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults.DefaultMapFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Focus Code Move frame focus chain step step_iff)

def validate (before : Frame) (c : Command) (r : Focus) : Code Focus :=
  .read fun h => insist (c.checked before (frame r h)) (.done r)

theorem validate_iff {m c t n} :
    Move (validate m c (focus n)) n.heap t ↔ c.checked m n = true ∧ t = n := by
  rw [Move,validate,Flow.Runs.read_iff,Flow.Linear.insisting]
  constructor
  · rintro ⟨ok,done⟩
    obtain ⟨eq,state⟩ := Flow.Runs.done_iff.mp done
    cases t; cases eq; cases state
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩; exact ⟨ok,.done⟩

def act (strict : Bool) (r : Focus) (c : Command) : Code Focus :=
  .read fun h => (step strict false r c.statement).bind (validate (frame r h) c)

theorem act_iff {strict m c n} :
    Move (act strict (focus m) c) m.heap n ↔ Step strict m c n := by
  rw [Move,act,Flow.Runs.read_iff]
  constructor
  · intro run
    obtain ⟨u,moved,check⟩ := chain.mp run
    obtain ⟨ok,rfl⟩ := validate_iff.mp check
    exact ⟨step_iff.mp moved,ok⟩
  · intro ok
    exact chain.mpr ⟨n,step_iff.mpr ok.moved,validate_iff.mpr ⟨ok.verified,rfl⟩⟩

def body (strict : Bool) := Flow.Thread.compile (act strict)

theorem body_iff {strict m cs t} :
    Move (body strict (focus m) cs) m.heap t ↔ Steps strict m cs t := by
  constructor
  · intro ran
    induction cs generalizing m with
    | nil =>
      obtain ⟨eq,state⟩ := Flow.Runs.done_iff.mp ran
      cases t; cases eq; cases state
      exact .done _
    | cons c cs ih =>
      obtain ⟨n,first,later⟩ := chain.mp ran
      exact .next (act_iff.mp first) (ih later)
  · intro steps
    induction steps with
    | done => exact .done
    | next first _ ih => exact chain.mpr ⟨_,act_iff.mpr first,ih⟩

theorem parameter {strict m x v n}
    (ran : Move (act strict (focus m) (.set (.localRef x) v)) m.heap n)
    (independent : m.links = []) :
    n.heap = DescriptorScripts.bindName m.heap x (constant v) ∧
      ∀ k, slot n k = slot m k :=
  (act_iff.mp ran).parameter independent

theorem index {strict m i v n}
    (ran : Move (act strict (focus m) (.set (.argument (.index i)) v)) m.heap n) :
    (∀ x, DescriptorScripts.lookup n.heap x = DescriptorScripts.lookup m.heap x) ∧
      slot n Assign.lengthKey = slot m Assign.lengthKey ∧
      slot n (Assign.indexKey i) = some (.fresh (constant v)) :=
  (act_iff.mp ran).index

end JsProof.Test262.ArgumentDefaults.DefaultMapFlow
