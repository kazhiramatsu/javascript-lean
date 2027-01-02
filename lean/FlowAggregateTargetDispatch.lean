import FlowErrorTextConvert
import ObjectProxyDispatch

/-!
Single-proxy Get for arbitrary hook implementations. Capture the target
and handler before lookup, forward a missing trap with the original
receiver and re-read the target descriptor only after a normal trap
result. Both abrupt exits keep the latest heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateTargetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key Outcome)
open Values (Text)
open ErrorTextComposition (Operation)
open Flow.ObjectEffect (next)
variable {S : Type} {h t : Heap S} {i j : ObjectId} {k : Key} {v : Objects.Value}

open Objects.Proxies (Hooks Method Link Direct Trapped)

def callback {A : Type} (f : Heap S → Outcome S A) : Operation S A :=
  .read fun w => .write (f w).2 (.done (f w).1)

theorem continued {A B : Type} (f : Heap S → Outcome S A) (rest : A → Operation S B)
    (g : A → Heap S → Option (Outcome S B)) (w : Heap S)
    (agrees : ∀ x u, effect (rest x) u = g x u) :
    effect (next (callback f) rest) w = (f w).bind g := by
  rw [next,sequence]
  have first : effect (callback f) w = some (f w) := rfl
  rw [first]
  rcases f w with ⟨status,u⟩
  cases status with
  | normal a => exact agrees a u
  | _ => rfl

def dispatch {A : Type} (hooks : Hooks S) (method : Method)
    (direct : ObjectId → Operation S A)
    (trap : ObjectId → ObjectId → ObjectId → Operation S A)
    (base : ObjectId) : Operation S A := .read fun w =>
  match hooks.link w base with
  | .ordinary => direct base
  | .revoked => .done .typeError
  | .live target handler =>
    match hooks.link w target with
    | .ordinary => next (callback (fun t => hooks.lookup t handler method)) fun
      | none => direct target
      | some id => trap id handler target
    | _ => .blocked "nested proxy"

theorem dispatch_eq {A : Type} (hooks : Hooks S) (method : Method) (base : ObjectId)
    (w : Heap S) {direct : ObjectId → Operation S A} {trapped : Trapped S A}
    {trap : ObjectId → ObjectId → ObjectId → Operation S A} {forward : Direct S A}
    (ordinary : ∀ id h, effect (direct id) h = forward h id)
    (taken : ∀ id handler target h,
      effect (trap id handler target) h = trapped h id handler target) :
    effect (dispatch hooks method direct trap base) w =
      Objects.Proxies.dispatch hooks method forward trapped w base := by
  rw [dispatch,effect,Objects.Proxies.dispatch]
  cases hooks.link w base with
  | ordinary => exact ordinary ..
  | revoked => rfl
  | live target handler =>
    dsimp only
    cases hooks.link w target with
    | ordinary =>
      apply continued
      intro id u
      cases id with
      | some => exact taken ..
      | none => exact ordinary ..
    | _ => rfl

def validate {A : Type} (target : ObjectId) (f : Heap S → Outcome S A)
    (accept : Objects.Object → A → Bool) : Operation S A :=
  next (callback f) fun x => .read fun w => fetch (w.node target) fun o =>
    if accept o x then .done (.normal x) else .done .typeError

theorem validate_eq {A : Type} (target : ObjectId) (f : Heap S → Outcome S A)
    (accept : Objects.Object → A → Bool) (w : Heap S) :
    effect (validate target f accept) w = Objects.Proxies.validate target (f w) accept := by
  rw [validate,Objects.Proxies.validate]
  apply continued
  intro x h
  rw [effect]
  apply lookup_eq
  intro o
  rw [Objects.Proxies.checked]
  cases accept o x <;> rfl

def get (hooks : Hooks S) (call : Objects.Calls S) (base : ObjectId)
    (key : Key) (receiver : Objects.Value) : Operation S Objects.Value :=
  dispatch hooks .read
    (fun id => .read fun w => AnnexIteration.read call id key receiver w.nodes.length)
    (fun f owner target => validate target
      (fun w => hooks.read w f owner target key receiver)
      (fun o value => Objects.Proxies.honorsRead value (o.own key))) base

theorem get_eq (hooks : Hooks S) (call : Objects.Calls S) (base : ObjectId)
    (key : Key) (receiver : Objects.Value) (w : Heap S) :
    effect (get hooks call base key receiver) w =
      Objects.Proxies.get hooks call w base key receiver :=
  dispatch_eq hooks .read base w (fun id u => AnnexIteration.read_eq call id key receiver _ u)
    (fun _ _ _ _ => validate_eq ..)

end JsProof.Test262.AggregateTargetComposition
