import FlowErrorOptionOrdinary

/-!
The proxy presence operation snapshots the live proxy target and
handler before looking up the trap. Only a negative normal return from
the trap can force a target descriptor check on the updated heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorSequenceComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCauseComposition (Ports Models next_eq)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (V causeKey)
variable {S : Type} {h t : Heap S} {i j : ObjectId} {v : V} {k : Key}

open Objects.Proxies (Link honorsOwn)
open Objects.Proxies.Presence (Hooks keyValue)

structure Handler (S : Type) where
  link : Heap S → ObjectId → Link
  method : ObjectId → Operation S (Option ObjectId)
  fire : ObjectId → V → List V → Operation S V

structure Agrees (dispatch : Handler S) (hooks : Hooks S) : Prop where
  link : ∀ h i, dispatch.link h i = hooks.link h i
  method : ∀ i h, effect (dispatch.method i) h = hooks.method h i
  fire : ∀ i r args h, effect (dispatch.fire i r args) h = hooks.call h i r args

def settle (target : ObjectId) (key : Key) (value : V) : Operation S Bool :=
  if Objects.Properties.truthy value then .done (.normal true)
  else .read fun w => fetch (w.node target) fun o =>
    if honorsOwn o key none then .done (.normal false) else .done .typeError

theorem settle_eq (i : ObjectId) (k : Key) (v : V) (w : Heap S) :
    effect (settle i k v) w = Objects.Proxies.Presence.settle i k v w := by
  rw [settle,Objects.Proxies.Presence.settle]
  cases Objects.Properties.truthy v with
  | true => rfl
  | false =>
    rw [ite_eq_right (by decide),ite_eq_right (by decide),effect]
    apply lookup_eq
    intro o
    rw [Objects.Proxies.checked]
    cases honorsOwn o k none <;> rfl

def route (dispatch : Handler S) (target handler : ObjectId) (key : Key) :
    Option ObjectId → Operation S Bool
  | none => ErrorCauseComposition.has target key
  | some id => next (dispatch.fire id (.object handler) [.object target,keyValue key])
    (settle target key)

def presence (dispatch : Handler S) (i : ObjectId) (k : Key) : Operation S Bool :=
  .read fun w =>
    match dispatch.link w i with
    | .ordinary => ErrorCauseComposition.has i k
    | .revoked => .done .typeError
    | .live target handler =>
      if dispatch.link w target = .ordinary then
        next (dispatch.method handler) (route dispatch target handler k)
      else .blocked "nested proxy"

variable {d : Handler S} {hooks : Hooks S}

theorem route_eq (ok : Agrees d hooks) (i j : ObjectId) (k : Key)
    (choice : Option ObjectId) (w : Heap S) :
    effect (route d i j k choice) w = Objects.Proxies.Presence.route hooks i j k choice w := by
  cases choice with
  | none => exact ErrorCauseComposition.has_eq ..
  | some id => exact next_eq (ok.fire ..) (settle_eq i k)

theorem presence_eq (ok : Agrees d hooks) (i : ObjectId) (k : Key) (w : Heap S) :
    effect (presence d i k) w = Objects.Proxies.Presence.run hooks w i k := by
  rw [presence,effect,Objects.Proxies.Presence.run,ok.link w i]
  cases hooks.link w i with
  | ordinary => exact ErrorCauseComposition.has_eq ..
  | revoked => rfl
  | live target handler =>
    dsimp only
    rw [ok.link]
    by_cases ordinary : hooks.link w target = .ordinary
    · rw [ite_eq_left ordinary,ite_eq_left ordinary]
      exact next_eq (ok.method ..) (route_eq ok target handler k)
    · rw [ite_eq_right ordinary,ite_eq_right ordinary]; rfl

theorem presence_iff (ok : Agrees d hooks) {c : Objects.Completion Bool} :
    Trace (presence d i k) h c t ↔ Objects.Proxies.Presence.Executed hooks h i k (c,t) := by
  rw [Trace,trace_iff,presence_eq ok,Objects.Proxies.Presence.run_iff]

end JsProof.Test262.ErrorSequenceComposition
