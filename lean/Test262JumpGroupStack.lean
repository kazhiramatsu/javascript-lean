import Test262JumpCatchRoute

/-!
Labels extend the set passed to the item and consume a matching break on the way back out. Each nested loop starts a distinct set. A continue past a disjoint inner set preserves its payload and resolves only at the target loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open TryFlow (LabelledAction)
open TryLoop (receives)
variable {S V : Type}

def wrap : List String → LabelledAction S V → LabelledAction S V
  | [],item => item
  | l :: ls,item => TryFlow.withLabel l (wrap ls item)

def finish : List String → TryFlow.Result V → TryFlow.Result V
  | [],r => r
  | l :: ls,r => TryFlow.closeLabel l (finish ls r)

theorem wrapped_iff {ls incoming item s t r} :
    wrap (S := S) (V := V) ls item incoming s = some (r,t) ↔
      ∃ e, item (incoming ++ ls) s = some (e,t) ∧ finish ls e = r := by
  induction ls generalizing incoming r with
  | nil =>
    rw [wrap,List.append_nil]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,eq⟩ => by rw [finish] at eq;cases eq;exact h⟩
  | cons x xs ih =>
    rw [wrap,TryFlow.labelled_iff]
    constructor
    · rintro ⟨u,pre,post⟩
      obtain ⟨e,ran,out⟩ := ih.mp pre
      rw [List.append_assoc,List.singleton_append] at ran
      exact ⟨e,ran,by rw [finish,out];exact TryFlow.closeLabel_iff.mpr post⟩
    · rintro ⟨e,ran,rfl⟩
      refine ⟨_,ih.mpr ⟨e,?_,rfl⟩,TryFlow.closeLabel_iff.mp rfl⟩
      rw [List.append_assoc,List.singleton_append]
      exact ran

theorem normal (ls : List String) (slot : Option V) :
    finish ls (.normal slot) = .normal slot := by
  induction ls with
  | nil => rfl
  | cons a ls ih => rw [finish,ih];rfl

theorem pass_continue (ls : List String) (target : Option String) (slot : Option V) :
    finish ls (.next target slot) = .next target slot := by
  induction ls with
  | nil => rfl
  | cons a ls ih => rw [finish,ih];rfl

theorem close_break (ls : List String) (name : String) (slot : Option V) :
    finish ls (.stop (some name) slot) =
      if receives name ls then .normal slot else .stop (some name) slot := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [finish,ih,receives]
    cases mem : receives name ls <;> by_cases same : name = a <;>
      simp only [TryFlow.closeLabel,same,ite_true,ite_false,Bool.false_eq_true]

theorem across {inside outside name} (miss : name ∉ inside)
    (hit : name ∈ outside) (slot : Option V) (inner outer : V) :
    let entered := TryLoop.route inside (.next (some name) slot)
    let out := finish inside (TryLoop.discharge inner entered)
    TryLoop.carry inner entered = none ∧
      out = .next (some name) (some (slot.getD inner)) ∧
      TryLoop.carry outer (TryLoop.route outside out) = some (slot.getD inner) := by
  obtain ⟨exit,ret⟩ := TryLoop.outer miss slot inner
  dsimp only
  rw [ret,pass_continue]
  exact ⟨exit,rfl,TryLoop.resume hit (some (slot.getD inner)) outer⟩

end JsProof.Test262.JumpGroup
