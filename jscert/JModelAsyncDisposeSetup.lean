import JModelAsyncDisposeReceipt

/-!
Keep the local receiver allocation, method checks, helper reservations
and forwarding subscriptions in program order. A rejection client looks
up then twice, before and after reserving the first carrier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Disposal
open Test262 AsyncDispose
open GeneratorMeta (key str)
open Flow.Linear (Code effect fetch)
open AsyncDelivery (commit through)

def require {S A : Type} (test : Prop) [Decidable test] (body : Code S A) : Code S A :=
  if test then body else .blocked "failed disposal setup"

theorem checking {S A B : Type} (p : Prop) [Decidable p] {s : S} {x : Code S A}
    {y : Option B} {f : B → A × S}
    (ok : effect x s = y.map f) :
    effect (require p x) s = ((guard p : Option Unit) >>= fun _ => y).map f := by
  by_cases hp : p
  · rw [require,ite_eq_left hp,guard,ite_eq_left hp]
    exact ok
  · rw [require,ite_eq_right hp,guard,ite_eq_right hp]
    rfl

def prepare (p : Plan) : Code World (Nat × Nat) :=
  fetch (setup p) fun h =>
  .write h <|
  require (method h (if p.raises then shared else p.receiver) = some disposeFn) <|
  if p.raises then
    let (main,t) := reserve h
    let (helper,u) := reserve t
    .write t <| .write u <|
    require (getValue u catchCtor (key "name") = some (str "CatchError")) <|
    require (getValue u disposeFn (key "call") = some (.object callId)) <|
    .done (main,helper)
  else require (p ≠ .absent) (.done (0,0))

theorem prepared (p : Plan) (seed : World) :
    effect (prepare p) seed = (AsyncDispose.start p).map (fun v => (v.2,v.1)) := by
  rw [prepare,Flow.Linear.lookup,AsyncDispose.start]
  cases setup p with
  | none => rfl
  | some h =>
    dsimp only [Option.bind_eq_bind,Option.bind,effect]
    apply checking
    cases p.raises with
    | false => apply checking; rfl
    | true =>
      rw [ite_eq_left rfl,effect,effect]
      apply checking
      apply checking
      rfl

def rejection (src : Cap) (dst : Nat) : Code World Unit :=
  .read fun h =>
  require (getValue h src.address (key "then") = some (.object thenFn)) <|
  let (carrier,s) := reserve h
  .write s <|
  require (getValue s src.address (key "then") = some (.object thenFn)) <|
  AsyncDelivery.proceed (forward s src.promise carrier) fun t =>
  let (approved,u) := reserve t
  .write u <|
  AsyncDelivery.proceed (subscribe u carrier (.checkError approved)) fun v =>
  .write (enqueue v (.install approved dst,success)) (.done ())

theorem rejection_eq (src : Cap) (dst : Nat) (s : World) :
    effect (rejection src dst) s = (rejects s src dst).map (Prod.mk ()) := by
  rw [rejection,effect,rejects]
  apply checking
  rw [effect]
  apply checking
  rw [through]
  apply AsyncDelivery.chain
  intro
  rw [effect,through]
  apply AsyncDelivery.chain
  intro
  rfl

def subscribeClient (main : Nat) (src : Nat) : Code World Unit :=
  .read fun t =>
  AsyncDelivery.proceed (subscribe t src (.resume main)) fun u =>
  let (unused,v) := reserve u
  .write v <| commit (subscribe v main (.done unused))

def wait (p : Plan) (main helper : Nat) (c : Cap) : Code World Unit :=
  if p.raises then (rejection c helper).bind fun _ => subscribeClient main helper
  else subscribeClient main c.promise

theorem subscriptions (p : Plan) (main helper : Nat) (c : Cap) (h : World) :
    effect (wait p main helper c) h = (waitFor p main helper c h).map (Prod.mk ()) := by
  rw [wait,waitFor]
  have installs (s : World) (id : Nat) :
      effect (subscribeClient main id) s = (do
        let u ← subscribe s id (.resume main)
        let (unused,v) := reserve u
        subscribe v main (.done unused)).map (Prod.mk ()) := by
    rw [subscribeClient,effect,through]
    apply AsyncDelivery.chain
    intro
    rw [effect,AsyncDelivery.committed]
  cases p.raises with
  | false => exact installs h c.promise
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.sequence,rejection_eq]
    cases rejects h c helper with
    | none => rfl
    | some t => exact installs t helper

end JsProof.JSCert.Registered.Disposal
