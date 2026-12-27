import Test262DynamicOptionLoad

/-!
Check the value of the last expression statement before draining promise jobs. The final synchronous assertion returns undefined in the enumerable proxy form. Every other final expression is a promise, still pending before its callback runs. In the direct case reach already dequeued the first reaction and its terminal result is still pending.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load
open Values
open ModuleDynamic (returned)

inductive Immediate : Form → Async.Value → Prop where
  | promise {f} : f.route = .direct → f.result = .promise 3 →
      (∃ s, ModuleJSON.reach = some s ∧ s.lookup 3 = some (.pending [])) →
      Immediate f (.promise 3)
  | awaitOperand : (∃ s, Adopt.launch = some s ∧ s.tasks.lookup 3 = some (.pending []) ∧
      s.tasks.lookup 4 = none) → Immediate .awaiting (.promise 3)
  | pair {path n} : (∃ s, Pair.begin = some s ∧ s.lookup 6 = some (.pending [])) →
      Immediate (.both path n) (.promise 6)
  | logged {count key} : Harness.Returns (some true) (.number (.ofNat 1)) (.number (.ofNat count)) →
      Harness.Returns (some true) (.text (ascii "type")) (.text key) →
      Immediate (.logging count key) (.scalar .undef)

theorem pending_terminal :
    ∃ s, ModuleJSON.reach = some s ∧ s.lookup 3 = some (.pending []) :=
  ⟨_,rfl,rfl⟩

theorem Launched.immediate_result {dep kind p} (h : Launched dep kind p) :
    Immediate p.form p.form.result := by
  obtain ⟨f,x,n⟩ := p
  cases f with
  | awaiting => exact .awaitOperand ⟨_,rfl,rfl,rfl⟩
  | both => exact .pair ⟨_,rfl,rfl⟩
  | logging count key =>
    obtain ⟨_,length,k⟩ := logged_once h
    exact .logged (.sameValue length) (.sameValue ((Harness.same_iff _ _).mpr (congrArg Datum.text k)))
  | _ => exact .promise rfl rfl pending_terminal

theorem Completed.before_jobs {strict root dep p m} (h : Completed strict root dep p m) :
    Immediate p.form p.form.result := h.issued.immediate_result

theorem Completed.before_resume {strict root dep path n m}
    (_ : Completed strict root dep ⟨.yielding,path,n⟩ m) (s : Interrupt.Store) :
    ∃ p, pause s .yielding = some p ∧ p.store = s ∧
      p.phase = .suspended .undef ∧ p.promise = .scalar .undef ∧
      Harness.Returns (some true) .undef .undef ∧ p.resume .undef = some undefined := by
  obtain ⟨p,step,phase,binding,store,resume⟩ := unassigned s .undef
  exact ⟨p,step,store,phase,binding,.sameValue rfl,resume⟩

end JsProof.Test262.DynamicOption.Load
