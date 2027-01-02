import JModelAsyncBatch

/-!
Adapters for models where the act of popping a job also appends the
dequeued payload to an observation log. The empty queue has no such
effect. Proceed writes through each successful intermediate state.
-/
set_option autoImplicit false
set_option Elab.async false
namespace JsProof.JSCert.Registered.AsyncDelivery
open Test262 Flow.Linear AsyncMachine

variable {S J A : Type}

def proceed (next : Option S) (k : S → Code S A) : Code S A :=
  fetch next (fun t => .write t (k t))

theorem through (x : Option S) (k : S → Code S A) (s : S) :
    effect (proceed x k) s = x.bind (fun t => effect (k t) t) := by
  cases x <;> rfl

def commit (next : Option S) : Code S Unit := proceed next (fun _ => .done ())

theorem committed (x : Option S) (s : S) :
    effect (commit x) s = x.map (Prod.mk ()) := by
  cases x <;> rfl

theorem push (x : Option A) (f : A → Option S) :
    (x.bind fun a => (f a).map (Prod.mk ())) = (x.bind f).map (Prod.mk ()) := by
  cases x <;> rfl

theorem chain {x : Option A} {f : A → Option S} {k : A → Option (Unit × S)}
    (h : ∀ a, k a = (f a).map (Prod.mk ())) :
    x.bind k = (x.bind f).map (Prod.mk ()) := by
  cases x with
  | some a => exact h a
  | none => rfl

def engine (q : S → List J) (pop : S → J → List J → S) (handle : S → J → Option S) :
    Reactions.Engine S J where
  queue := q
  pop s := match q s with
    | [] => s
    | j::rest => pop s j rest
  handle := handle

variable {q : S → List J} {pop : S → J → List J → S} {handle : S → J → Option S}
    {s t u : S} {j : J} {rest history : List J}

theorem received (head : q s = j::rest) (step : handle (pop s j rest) j = some t)
    (tail : Reactions.Runs (engine q pop handle) t history u) :
    Reactions.Runs (engine q pop handle) s (j::history) u := by
  refine .next head ?_ tail
  simp only [engine,head,step]

theorem unpack (head : (engine q pop handle).queue s = j::rest)
    (step : (engine q pop handle).handle ((engine q pop handle).pop s) j = some t) :
    q s = j::rest ∧ handle (pop s j rest) j = some t := by
  change q s = j::rest at head
  simp only [engine,head] at step
  exact ⟨head,step⟩

end JsProof.JSCert.Registered.AsyncDelivery
