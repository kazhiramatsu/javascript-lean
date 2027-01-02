import JModelDescriptorRecovery

/-!
Keep the last normal prefix, failing action and three handler states
in one observation. Replacing every unexecuted action after the first
TypeError leaves the handler and the rest of the execution unchanged.
The declaration pass and syntactic checks are separate obligations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DescriptorControl
open Test262 Test262.Descriptors
open DescriptorScripts (V Store Action Statement)
open Flow (Runs)
variable {sys : Descriptors.Runtime} {h t u : Store} {strict helper range : Bool}
  {a : DescriptorScripts.Action} {actions prior tail : List DescriptorScripts.Action}
  {src : String}

open DescriptorRecovery (Block Handler Normal)

def normalStep (strict : Bool) (a : DescriptorScripts.Action) : Code Unit :=
  (action strict a).bind fun
    | .normal _ => Flow.ObjectEffect.inspect fun s => !s.extra.invalid
    | _ => .blocked "expected normal descriptor evaluation"

theorem normal_iff :
    Runs sys (normalStep strict a) h () t ↔
      (∃ v, Runs sys (action strict a) h (.normal v) t) ∧ t.extra.invalid = false := by
  rw [normalStep,Runs.bind_iff]
  constructor
  · rintro ⟨r,mid,step,next⟩
    cases r with
    | normal v =>
      obtain ⟨clean,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp next
      exact ⟨⟨v,step⟩,(Bool.not_eq_true' _).mp clean⟩
    | _ => cases next
  · rintro ⟨⟨v,step⟩,clean⟩
    exact ⟨.normal v,t,step,Flow.ObjectEffect.inspect_iff.mpr ⟨(Bool.not_eq_true' _).mpr clean,rfl⟩⟩

def before (strict : Bool) := Flow.Series.compile (normalStep strict)

theorem before_iff :
    Runs sys (before strict prior) h () t ↔ Normal strict h prior t := by
  constructor
  · induction prior generalizing h with
    | nil => intro ran; cases Flow.Series.empty.mp ran; exact .done
    | cons a rest ih =>
      intro ran
      obtain ⟨_,one,more⟩ := Flow.Series.cons.mp ran
      obtain ⟨⟨_,hit⟩,ok⟩ := normal_iff.mp one
      exact .more (action_iff.mp hit) ok (ih more)
  · intro done
    induction done with
    | done => exact .done
    | more hit valid _ ih =>
      exact Flow.Series.cons.mpr ⟨_,normal_iff.mpr ⟨⟨_,action_iff.mpr hit⟩,valid⟩,ih⟩

variable {c : Handler} {xs ys : List Block}

theorem inspect_failure
    (trace : Runs sys (blocks strict helper (xs ++ .attempt actions c :: ys)) h () t) :
    ∃ entry prior bad skipped last caught p q after,
      actions = prior ++ bad :: skipped ∧ Runs sys (blocks strict helper xs) h () entry ∧
      Runs sys (before strict prior) entry () last ∧
      Runs sys (action strict bad) last .typeError caught ∧ caught.extra.invalid = false ∧
      Runs sys (compile strict helper c.before) caught () p ∧
      Runs sys (note c.record) p () q ∧ q.nodes = p.nodes ∧
      Runs sys (compile strict helper c.after) q () after ∧ Runs sys (blocks strict helper ys) after () t := by
  obtain ⟨entry,start,more⟩ := cut.mp trace
  obtain ⟨after,attempt,rest⟩ := Flow.Series.cons.mp more
  obtain ⟨caught,failed,ran⟩ := follow_iff.mp attempt
  obtain ⟨prior,bad,skipped,last,eq,normal,failure,valid⟩ := stop_iff.mp failed
  obtain ⟨p,earlier,tail⟩ := follow_iff.mp ran
  obtain ⟨q,record,later⟩ := follow_iff.mp tail
  exact ⟨entry,prior,bad,skipped,last,caught,p,q,after,eq,start,before_iff.mpr normal,
    action_iff.mpr failure,valid,earlier,record,note_preserves record,later,rest⟩

theorem dead_suffix {bad : DescriptorScripts.Action} {caught last : Store}
    (normal : Runs sys (before strict prior) h () last)
    (hit : Runs sys (action strict bad) last .typeError caught)
    (valid : caught.extra.invalid = false) :
    Runs sys (blocks strict helper (.attempt (prior ++ bad :: tail) c :: ys)) h () t ↔
      ∃ after, Runs sys (handler strict helper c) caught () after ∧
        Runs sys (blocks strict helper ys) after () t := by
  have fail : Runs sys (untilThrow strict false (prior ++ bad :: tail)) h () caught :=
    first_iff.mpr (DescriptorRecovery.stop_after (before_iff.mp normal) (action_iff.mp hit) valid)
  constructor
  · intro trace
    obtain ⟨after,one,more⟩ := Flow.Series.cons.mp trace
    obtain ⟨mid,other,run⟩ := follow_iff.mp one
    have eq := Option.some.inj ((DescriptorFlow.callback_iff.mpr (first_iff.mp fail)).symm.trans
      (DescriptorFlow.callback_iff.mpr (first_iff.mp other)))
    cases eq
    exact ⟨after,run,more⟩
  · rintro ⟨after,run,more⟩
    exact Flow.Series.cons.mpr ⟨after,follow_iff.mpr ⟨caught,fail,run⟩,more⟩

end JsProof.JSCert.Registered.DescriptorControl
