import Test262DescriptorIntrinsicSlotModel

/-! Tie the helper and all live observations to the descriptor
machine. In addition, the value and attribute updates up to the
first helper probe lift to every extensible object missing this key. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorIntrinsicSlot
open Objects
open Values (Text)

def validates (p : Plan) : Bool := match changes p with
  | some ds => (SlotProjection.run true none ds).isSome
  | none => false

def Transport (key : Text) (p : Plan) :=
  ∃ ds result, changes p = some ds ∧
    ∀ o : Object, o.extensible = true → o.own (.string key) = none →
      ∃ t, SlotProjection.Writes (.string key) o ds t ∧ t.own (.string key) = result ∧
        t.prototype = o.prototype ∧ t.extensible = o.extensible ∧
        ∀ j, j ≠ .string key → t.own j = o.own j

theorem transported {p} (key : Text) (ok : validates p = true) : Transport key p := by
  unfold validates at ok
  cases made : changes p with
  | none => rw [made] at ok;cases ok
  | some ds =>
    rw [made] at ok
    change (SlotProjection.run true none ds).isSome = true at ok
    cases did : SlotProjection.run true none ds with
    | none => rw [did] at ok;cases ok
    | some result =>
      refine ⟨ds,result,made,?_⟩
      intro o active missing
      obtain ⟨t,steps,seen⟩ := SlotProjection.fresh_iff.mp did o active missing
      exact ⟨t,steps,seen,steps.frame⟩

def execute (helper : Bool) (key : Text) (p : Plan) :=
  validates p && DescriptorScripts.check .both helper (project key p)

def Executes (helper : Bool) (key : Text) (p : Plan) :=
  Transport key p ∧ ∀ strict, DescriptorScripts.Completes strict helper (project key p)

theorem executed {helper key p} (ok : execute helper key p = true) : Executes helper key p := by
  obtain ⟨valid,checked⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨transported key valid, fun strict =>
    DescriptorScripts.check_iff.mp checked strict (by cases strict <;> rfl)⟩

def check (helper : Bool) : Program → Bool
  | [q] => available q && execute helper q.key q.plan
  | _ => false

def Verified (helper : Bool) (p : Program) :=
  ∃ q, p = [q] ∧ available q = true ∧ Executes helper q.key q.plan

theorem verified {helper p} (ok : check helper p = true) : Verified helper p := by
  obtain _|⟨q,tail⟩ := p
  · cases ok
  cases tail with
  | cons _ _ => cases ok
  | nil =>
    obtain ⟨fresh,ran⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨q,rfl,fresh,executed ran⟩

end JsProof.Test262.DescriptorIntrinsicSlot
