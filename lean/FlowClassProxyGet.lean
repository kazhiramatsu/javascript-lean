import FlowClassProxyDispatch

/-! Read invariants refer to the target descriptor after the trap
    returns. An abrupt lookup or trap skips all remaining steps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyEffect
open Objects Proxies
open ObjectEffect (Code)
open Effect (Implements)

variable {S Q R A : Type} {sys : System (Objects.Heap S) Q R}

def check (target : ObjectId) (accept : Object → A → Bool) (v : A) : Code S Q R A :=
  .read fun h =>
    match h.node target with
    | none => .blocked "absent target"
    | some o => if accept o v then .done (.normal v) else .done .typeError

theorem check_iff (target : ObjectId) (accept : Object → A → Bool) (v : A) :
    Implements sys (check target accept v) (fun h => do
      let o ← h.node target
      checked (accept o v) h v) := by
  intro h out t
  dsimp only [check]
  rw [Runs.read_iff]
  cases h.node target with
  | none => exact Implements.blocked _
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,checked]
    cases accept o v <;> exact Implements.done _

def validate (target : ObjectId) (step : Code S Q R A)
    (accept : Object → A → Bool) : Code S Q R A :=
  ObjectEffect.next step (check target accept)

theorem validate_iff (target : ObjectId) {step : Code S Q R A}
    {op : Heap S → Outcome S A} (accept : Object → A → Bool)
    (run : Implements sys step (fun h => some (op h))) :
    Implements sys (validate target step accept)
      (fun h => Proxies.validate target (op h) accept) :=
  ObjectEffect.chain run (g := fun v h => do
    let o ← h.node target
    checked (accept o v) h v) (fun v => check_iff target accept v)

def get (link : Heap S → ObjectId → Link) (base : ObjectId)
    (lookup : ObjectId → Code S Q R (Option ObjectId))
    (trap : ObjectId → ObjectId → ObjectId → Key → Objects.Value → Code S Q R Objects.Value)
    (call : Calls S) (k : Key) (receiver : Objects.Value) : Code S Q R Objects.Value :=
  dispatch link base lookup
    (fun i => ObjectEffect.lift (fun h => Objects.get call h i k receiver h.nodes.length))
    (fun f id target => validate target (trap f id target k receiver)
      (fun o value => honorsRead value (o.own k)))

theorem get_iff (ops : Hooks S) (base : ObjectId)
    {lookup : ObjectId → Code S Q R (Option ObjectId)}
    {trap : ObjectId → ObjectId → ObjectId → Key → Objects.Value → Code S Q R Objects.Value}
    (select : ∀ id, Implements sys (lookup id) (fun h => some (ops.lookup h id .read)))
    (invoke : ∀ f id target key receiver, Implements sys (trap f id target key receiver)
      (fun h => some (ops.read h f id target key receiver)))
    (call : Calls S) (k : Key) (receiver : Objects.Value) :
    Implements sys (get ops.link base lookup trap call k receiver)
      (fun h => Proxies.get ops call h base k receiver) :=
  dispatch_iff ops .read base
    (ordinary := fun h i => Objects.get call h i k receiver h.nodes.length)
    (trapped := fun h f id target => Proxies.validate target (ops.read h f id target k receiver)
      (fun o value => honorsRead value (o.own k)))
    select (fun _ => ObjectEffect.atomic _)
    (fun f id target => validate_iff target _ (invoke f id target k receiver))

end JsProof.Flow.ProxyEffect
