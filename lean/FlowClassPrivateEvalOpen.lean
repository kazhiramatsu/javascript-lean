import FlowClassFreshPublic
import Test262ClassPrivateEvalActivation

/-! Eval entry validates the private name before the optional marker
    assignment. The execution world is the surrounding class world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PrivateEval.DirectFlow
open Values Objects FreshFlow
open Flow (Runs)

variable {s t : Fresh.World}

def instantiate (c : Code) (env : Fresh.Env) (marker : Bool) : FreshFlow.Task PrivateEval.Entry :=
  .read fun _ =>
    if c.valid env then .done (.execute (c.marker.isSome || marker))
    else .done (.rejected marker)

theorem instantiate_iff {c env flag e} :
    Runs machine (instantiate c env flag) s e t ↔ c.instantiate env flag = e ∧ s = t := by
  rw [instantiate,Runs.read_iff,Code.instantiate]
  split <;> exact Runs.done_iff

theorem before_marker {c env flag} :
    Runs machine (instantiate c env flag) s (.rejected flag) t ↔
      (¬ ∃ b, PrivateScope.Resolves c.label env b) ∧ s = t := by
  rw [instantiate_iff,Code.rejects_iff,and_iff_left rfl]

def early (e : Early) : FreshFlow.Task (List PrivateEval.Event) :=
  (instantiate e.code e.host.env false).bind fun
    | .rejected marker =>
      if marker = e.expect then .done [.caught .syntax,.same (.flag marker) (.flag e.expect)]
      else .blocked "marker changed before syntax error"
    | .execute _ => .blocked "expected a private-name syntax error"

theorem early_iff {e out} :
    Runs machine (early e) s out t ↔ e.Passed out ∧ s = t := by
  rw [early,Runs.bind_iff]
  constructor
  · rintro ⟨entry,_,ran,rest⟩
    obtain ⟨hit,rfl⟩ := instantiate_iff.mp ran
    cases entry with
    | execute => cases rest
    | rejected flag =>
      obtain ⟨missing,rfl⟩ := Code.rejects_iff.mp hit
      dsimp only at rest
      split at rest
      · rename_i eq
        cases rest
        exact ⟨⟨missing,eq.symm,by rw [← eq]⟩,rfl⟩
      · cases rest
  · rintro ⟨⟨missing,marker,rfl⟩,rfl⟩
    refine ⟨_,_,before_marker.mpr ⟨missing,rfl⟩,?_⟩
    rw [marker]
    exact .done

def run (a : Activation) : FreshFlow.Task (Objects.Completion Fresh.V) :=
  (instantiate a.code a.ctx.env false).bind fun
    | .execute false =>
      if a.code.target = .receiver then access a.access a.ctx a.receiver a.args
      else .blocked "expected the current receiver"
    | _ => .blocked "eval entry did not reach the access"

theorem run_iff {a result} :
    Runs machine (run a) s result t ↔ a.Ran s (result,t) := by
  rw [run,Runs.bind_iff]
  constructor
  · rintro ⟨entry,_,one,rest⟩
    obtain ⟨entered,rfl⟩ := instantiate_iff.mp one
    rcases entry with _|(_|_)
    · cases rest
    · dsimp only at rest
      split at rest
      · rename_i target
        exact ⟨⟨entered,target⟩,(Code.entered entered).1,access_iff.mp rest⟩
      · cases rest
    · cases rest
  · rintro ⟨⟨entered,target⟩,_,result⟩
    refine ⟨_,_,instantiate_iff.mpr ⟨entered,rfl⟩,?_⟩
    rw [target]
    exact access_iff.mpr result

end JsProof.Test262.Classes.PrivateEval.DirectFlow
