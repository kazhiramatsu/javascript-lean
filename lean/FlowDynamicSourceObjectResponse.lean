import FlowDynamicActiveScript
import FlowDynamicSourcePhase
import Test262DynamicSourceObject

/-!
The source hook supplies an opaque identity. Validate the one request
and empty attributes, run the source-phase continuation and settle the
caller's pending promise. Neither linking nor evaluation runs here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicSourceObjectComposition
open Modules (File)

open DynamicActive (Request Batch Tasks)
open DynamicSource (Host)
open Flow.Linear (effect fetch insist machine expansion)
open DynamicSourceComposition (resume)
variable {σ : Type}

def accepts (r : Request) :=
  r.attributes.isEmpty && decide (Modules.Parse.ascii r.name = some "<module source>")

def deliver (api : Host σ) (id : Nat) (b : Batch) : Flow.Linear.Code σ Tasks :=
  match b.requests with
  | [r] =>
    insist (accepts r) <|
      (resume api ⟨{},some (.object id)⟩ .source).bind fun response =>
        match response with
        | .fulfill v => .read fun _ =>
          fetch (b.tasks.settle r.id (.fulfilled v)) fun t => .done t
        | .reject _ => .blocked "a source object was supplied"
  | _ => .blocked "one source request expected"

theorem deliver_eq (api : Host σ) (id : Nat) (b : Batch) (s : σ) :
    effect (deliver api id b) s = DynamicSourceObject.deliver api s id b := by
  unfold deliver DynamicSourceObject.deliver
  match b.requests with
  | [] | _ :: _ :: _ => rfl
  | [r] =>
    dsimp only
    unfold accepts
    cases r.attributes.isEmpty && decide (Modules.Parse.ascii r.name = some "<module source>") with
    | false => rfl
    | true =>
      let next := b.tasks.settle r.id (.fulfilled (.object id))
      change effect (fetch next (fun t => .done t)) s = (next >>= fun t => some (t,s))
      cases next <;> rfl

def Delivered (api : Host σ) (id : Nat) (b : Batch) (s : σ) (t : Tasks) (u : σ) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (deliver api id b) s) (Flow.VM.start (.done t) u)

variable {api : Host σ} {id : Nat} {b : Batch} {s u : σ} {t : Tasks}

theorem delivered_iff : Delivered api id b s t u ↔
    DynamicSourceObject.deliver api s id b = some (t,u) := by
  rw [Delivered,Flow.Linear.trace_iff,deliver_eq]

theorem Delivered.frame (h : Delivered api id b s t u) :
    u = s ∧ ∃ r, b.requests = [r] ∧ accepts r = true ∧
      b.tasks.settle r.id (.fulfilled (.object id)) = some t := by
  rw [Delivered,Flow.Linear.trace_iff,deliver] at h
  split at h
  next r hr =>
    cases yes : accepts r with
    | false => rw [yes] at h; cases h
    | true =>
      rw [yes] at h
      change effect (fetch (b.tasks.settle r.id (.fulfilled (.object id))) (fun v => .done v)) s =
        some (t,u) at h
      cases done : b.tasks.settle r.id (.fulfilled (.object id)) with
      | none => rw [done] at h; cases h
      | some v =>
        rw [done] at h
        change some (v,s) = some (t,u) at h
        cases h
        exact ⟨rfl,r,hr,yes,done⟩
  next => cases h

theorem Delivered.independent {τ : Type} (h : Delivered api id b s t u)
    (other : Host τ) (x : τ) : Delivered other id b x t x := by
  obtain ⟨_,r,one,ok,ready⟩ := h.frame
  rw [Delivered,Flow.Linear.trace_iff,deliver,one]
  change effect (insist (accepts r) _) x = _
  rw [ok]
  change effect (fetch (b.tasks.settle r.id (.fulfilled (.object id))) (fun v => .done v)) x = _
  rw [ready]
  rfl

end JsProof.Test262.DynamicSourceObjectComposition
