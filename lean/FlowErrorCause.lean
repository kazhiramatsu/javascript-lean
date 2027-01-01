import FlowProxyMatch
import FlowErrors

/-!
The slot for cause may come from an inherited property or a changing
proxy. Compare just the selected operations with InstallErrorCause,
including all exceptional exits, then recover either derivation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Errors
open Test262.ErrorCause (Access causeKey Installed)
open Objects (Outcome)
open Proxy (Agrees lift)
variable {sys : Machine} {m : Module} {op : Access Slots}
  {s t : World} {i j : Nat} {x v : Val} {k : Key} {r : Exit Unit}

theorem define_agrees :
    Agrees sys (define i k v) s (Test262.ErrorCause.define i k v s.heap) := by
  apply Agrees.read
  cases eq : Test262.ErrorCause.define i k v s.heap with
  | none => exact Agrees.stops _
  | some pair =>
    obtain ⟨o,_,_,_,done⟩ := Test262.ErrorCause.define_iff.mp eq
    cases done
    exact Runs.write .done

def confirm (result : Option (Outcome Slots Bool)) :=
  result.map (Outcome.map flag)

def CauseReady (sys : Machine) (m : Module) (op : Access Slots) (s : World) : Val → Prop
  | .object j =>
    Agrees sys (.send (.intercept j (.has causeKey))) s (confirm (op.has s.heap j causeKey)) ∧
    ∀ h, op.has s.heap j causeKey = some (.normal true,h) →
      Agrees sys (Act.readAt m j causeKey) {s with heap := h} (op.get h j causeKey)
  | _ => True

theorem next {A B : Type} {p : Action A} {k : A → Action B} {a : A} {h : Heap}
    {q : Option (Outcome Slots B)} (first : Runs sys p s (.ok a) {s with heap := h})
    (rest : Agrees sys (k a) {s with heap := h} q) : Agrees sys (Act.bind p k) s q := by
  cases q with
  | some pair => obtain ⟨_,_⟩ := pair; exact first.thenDo rest
  | none =>
    intro r t ran
    obtain ⟨_,_,step,last⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,rfl⟩ := step.deterministic first
    exact rest _ _ last

theorem cause_agrees (ready : CauseReady sys m op s x) :
    Agrees sys (cause m i x) s (Test262.ErrorCause.install op s.heap i x) := by
  cases x with
  | symbol | primitive => exact Runs.done
  | object j =>
    obtain ⟨has,get⟩ := ready
    unfold cause Test262.ErrorCause.install
    cases eq : op.has s.heap j causeKey with
    | none =>
      rw [eq] at has
      intro r t run
      obtain ⟨_,_,first,_⟩ := Runs.bind_iff.mp run
      exact has _ _ first
    | some pair =>
      rw [eq] at has
      obtain ⟨a,h⟩ := pair
      cases a with
      | typeError | throwValue =>
        exact Runs.aborted has
      | normal b =>
        cases b with
        | false => exact Runs.thenDo has .done
        | true =>
          have got := get h eq
          have assigned := Agrees.chain (next := Test262.ErrorCause.define i causeKey)
            (k := define i causeKey) got (fun _ _ _ => define_agrees)
          apply next (a := flag true) (h := h) has
          exact assigned

theorem cause_iff (ready : CauseReady sys m op s x) :
    Runs sys (cause m i x) s r t ↔
      ∃ c h, Installed op s.heap i x (c,h) ∧ r = lift c ∧ t = {s with heap := h} := by
  rw [(cause_agrees ready).iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Test262.ErrorCause.install_iff Iff.rfl

end JsProof.Flow.Errors
