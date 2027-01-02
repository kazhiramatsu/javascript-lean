import FlowTypedPresenceResult

/-! The post-trap descriptor matters only when the result is falsy.
Use the real World target and extensibility queries at that point. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PresenceBridge
open Objects (Outcome Object)
open Objects.Proxies.Presence (Hooks keyValue)
open Proxy (Agrees Target links lift)
variable {s t : World} {m : Module} {sys : Machine} {k : Key}
  {i handler target fn : Nat} {hooks : Hooks Slots} {v : Val}
open Proxy (mayHide missing validated after_ok)
open Objects.Proxies (honorsOwn checked)
open Objects.Proxies.Presence (settle)

theorem hide {o : Object} (base : Target m s.heap target o) :
    Runs sys (mayHide m target k) s
      (if honorsOwn o k none then .ok () else .error .typeError) s := by
  rw [mayHide,after_ok (base.own k)]
  unfold honorsOwn
  cases o.own k with
  | none => exact Runs.thenDo .done .done
  | some d =>
    dsimp only [missing]
    cases d with
    | data _ _ _ conf | accessor _ _ _ conf =>
      cases conf with
      | false => exact Runs.aborted .done
      | true =>
        have step := base.flexible (sys:=sys)
        cases ext : o.extensible with
        | false =>
          rw [ext] at step
          apply Runs.aborted
          change Runs sys (Act.bind (Proxy.openCheck target)
            (fun ok => validated ok (none : Option Objects.Descriptor))) s _ s
          rw [after_ok step]
          exact .done
        | true =>
          rw [ext] at step
          have endOk : Runs sys (Act.bind (Proxy.openCheck target)
              (fun ok => validated ok (none : Option Objects.Descriptor))) s (.ok none) s := by
            rw [after_ok step]
            exact .done
          exact endOk.thenDo .done

def finish (m : Module) (target : Nat) (k : Key) (v : Val) : Action Val :=
  if truth v then Act.pure (flag true)
  else Act.bind (mayHide m target k) fun _ => Act.pure (flag false)

theorem finish_agrees
    (targetOK : truth v = false → ∃ o, Target m s.heap target o) :
    Agrees sys (finish m target k v) s (rendered (settle target k v s.heap)) := by
  rw [finish,settle,← truth_eq]
  cases truthValue : truth v with
  | true => exact Runs.done
  | false =>
    obtain ⟨o,base⟩ := targetOK truthValue
    rw [base.node]
    have step := hide (sys:=sys) (k:=k) base
    change Agrees sys _ _ (rendered (checked (honorsOwn o k none) s.heap false))
    cases h : honorsOwn o k none <;> rw [h] at step
    · exact Runs.aborted step
    · exact step.thenDo .done

end JsProof.Flow.PresenceBridge
