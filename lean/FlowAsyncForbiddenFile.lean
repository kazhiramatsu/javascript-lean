import FlowAsyncForbiddenTrace

/-!
Certify the unextended host and every helper extension admitted by the
source mode. A failed static criterion on a parsed program has an actual
two-job execution in the distinguished sloppy host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncForbiddenComposition
open Classes
open Classes.Restricted (Probe Own)
open AsyncForbidden (Job World Observation Check Frame Phase Safe)
open Flow (Runs)

open Classes.Restricted (alternative alternative_allowed)

def Success (p : AsyncForbidden.Program) (strict : Bool) : Prop :=
  Finishes p .absent ∧ ∀ h, p.Allowed strict h → Finishes p h

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncForbidden.lexAll strict effective ts ∧
    AsyncForbidden.parse ts = some p ∧ Success p strict

variable {p : AsyncForbidden.Program} {strict : Bool} {effective : String}

theorem success_iff : Success p strict ↔ p.Success strict := by
  constructor
  · exact fun r => ⟨finishes_iff.mp r.1,fun h ok => finishes_iff.mp (r.2 h ok)⟩
  · exact fun r => ⟨finishes_iff.mpr r.1,fun h ok => finishes_iff.mpr (r.2 h ok)⟩

theorem robust (p : AsyncForbidden.Program) : p.check = true ↔ Success p false :=
  (AsyncForbidden.robust p).trans success_iff.symm

theorem checked (ok : p.check = true) (mode : Bool) : Success p mode :=
  success_iff.mpr (AsyncForbidden.Program.success ok mode)

theorem pass_iff : Pass strict effective ↔ AsyncForbidden.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,lex,parsed,ok⟩; exact ⟨ts,p,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨ts,p,lex,parsed,ok⟩; exact ⟨ts,p,lex,parsed,success_iff.mpr ok⟩

theorem pass {src header body : String} {ts : AsyncForbidden.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncForbidden.lexAll body = .ok ts) (read : AsyncForbidden.parse ts = some p)
    (ok : p.check = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith _ bind comment tokens mode,read,checked ok mode⟩

theorem Pass.effects (proof : Pass strict effective) :
    ∃ ts p, LexedWith AsyncForbidden.lexAll strict effective ts ∧
      AsyncForbidden.parse ts = some p ∧
      ∀ h, p.Allowed strict h →
        ∃ o js t, Trace p h o js t ∧ (p.events h).all Check.passed = true ∧
          t.helper.count = p.final ∧ js.length = 2 ∧
          t.runtime.reports = [Async.undef] ∧
          t.runtime.tasks.queue = [] ∧ t.runtime.tasks.unhandled = [] := by
  obtain ⟨ts,p,lex,parsed,accepted⟩ := proof
  refine ⟨ts,p,lex,parsed,?_⟩
  intro h ok
  have done := finishes_iff.mp (accepted.2 h ok)
  have count := congrArg Frame.count done.committed
  exact ⟨_,_,_,complete done.checked.safe h,done.all_passed,count,rfl,done.notified,done.drained⟩

theorem failure (scope : Safe p) (bad : p.check = false) :
    ∃ o js t, p.Allowed false alternative ∧ Trace p alternative o js t ∧
      js.length = 2 ∧ ¬ Async.Accepted .normal t.runtime.observed ∧
      ((o.ok = false ∧ t.runtime.reports = [.testError 0,Async.undef]) ∨
       (o.ok = true ∧ t.runtime.reports = [.testError 1])) ∧
      t.runtime.tasks.queue = [] ∧ t.runtime.tasks.unhandled = [] := by
  let h := alternative
  have path := complete scope h
  obtain ⟨allowed,_,no,_,empty,quiet⟩ := scope.refuted bad
  refine ⟨_,_,_,allowed,path,rfl,no,?_,empty,quiet⟩
  rw [path.reports]
  cases hit : (p.observation h).ok with
  | false => exact .inl ⟨rfl,rfl⟩
  | true =>
    have miss : p.compared h = false := by
      cases res : p.compared h with
      | false => rfl
      | true => exact False.elim (no ((AsyncForbidden.accepted _ _ _).mpr ⟨hit,res⟩))
    exact .inr ⟨rfl,by
      change AsyncForbidden.notifications true (p.compared h) = _
      rw [miss]; rfl⟩

theorem refuted {src header body : String} {ts : AsyncForbidden.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncForbidden.lexAll body = .ok ts) (read : AsyncForbidden.parse ts = some p)
    (bad : p.check = false) :
    AsyncForbidden.Diagnostic (script false src) ∧
      ∃ o js t, Trace p alternative o js t ∧ ¬ Async.Accepted .normal t.runtime.observed := by
  obtain ⟨o,js,t,_,path,_,no,_⟩ := failure (AsyncForbidden.safe (AsyncForbidden.parsed read).2) bad
  exact ⟨AsyncForbidden.refuted bind comment tokens read bad,o,js,t,path,no⟩

end JsProof.Test262.AsyncForbiddenComposition
