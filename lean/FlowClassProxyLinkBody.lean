import FlowClassProxyLinkChange

/-! Bind trap arguments, then run every effect in order. A thrown
    callback preserves all preceding writes and its own trap event. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def inner (env : Env) : Inner → Code Unit
  | .save x a =>
    insist (ProxyCall.lookup env x).isNone <|
    (term env a).bind fun v => assign false x v
  | .add x =>
    insist (ProxyCall.lookup env x).isNone <|
    .read fun s => fetch (ProxyCall.lookup s.vars x) fun
    | .primitive (.number n) =>
      fetch (CallbackScripts.exactAdd n (.ofNat 1)) fun v =>
        assign false x (.primitive (.number v))
    | _ => .blocked "expected number"
  | .push x units => (idOf env x).bind fun i => push i units
  | .set x proto => (idOf env x).bind fun i =>
    (term env proto).bind fun v =>
    fetch (asProto v) fun parent =>
    (update i parent).bind fun
      | true => .done ()
      | false => .blocked "callback prototype update rejected"
  | .prevent x => (idOf env x).bind prevent

theorem inner_effect (env cmd s) :
    Flow.Linear.effect (inner env cmd) s = (ProxyPrototype.effect s env cmd).map receipt := by
  cases cmd with
  | save x a =>
    rw [inner,ProxyPrototype.effect]
    apply allow
    intro _
    apply value (term_effect env a s)
    exact fun v t => assigned false x v t
  | add x =>
    rw [inner,ProxyPrototype.effect]
    apply allow
    intro _
    rw [Flow.Linear.effect]
    apply found
    intro v
    cases v with
    | primitive d =>
      cases d with
      | number n =>
        apply found
        exact fun v => assigned false x (.primitive (.number v)) s
      | _ => rfl
    | _ => rfl
  | push x units =>
    rw [inner,ProxyPrototype.effect]
    exact after (identity_effect env x s) fun i => pushed i units s
  | set x p =>
    rw [inner,ProxyPrototype.effect]
    apply after (identity_effect env x s)
    intro i
    apply value (term_effect env p s)
    intro v t
    apply found
    intro parent
    apply value (updated i parent t)
    intro b h
    cases b <;> rfl
  | prevent x =>
    rw [inner,ProxyPrototype.effect]
    exact after (identity_effect env x s) fun i => prevented i s

def body (env : Env) := Flow.Series.compile (inner env)

theorem body_effect (env xs s) :
    Flow.Linear.effect (body env xs) s = (effects env s xs).map receipt :=
  Flow.Linear.Commands.series (walk := effects env) (run := fun s cmd => ProxyPrototype.effect s env cmd)
    (inner_effect env) (fun _ => rfl) (fun _ _ _ => rfl) s xs

def pack (out : Action) : Reply × World := ((out.1,out.2.1),out.2.2)
def Same (p : Work) (s : World) (out : Option Action) : Prop :=
  Flow.Linear.effect p s = out.map pack

def callback (i : ObjectId) (link : Link) (q : Query) (cb : Callback) : Work :=
  let env := bindArgs cb.params (.object link.target :: q.extra)
  (body env cb.effects).bind fun _ =>
  let event := called i link q
  match cb.exit with
  | .normal expr => (term env expr).bind fun v => .done (.normal v,[event])
  | .raises => .done (.abrupt (.callback q.method),[event])

theorem called_effect (i link q cb s) :
    Same (callback i link q cb) s (call s i link q cb) := by
  dsimp only [Same,callback,call]
  rw [sequence,body_effect]
  cases effects (bindArgs cb.params (.object link.target :: q.extra)) s cb.effects with
  | none => rfl
  | some t =>
    dsimp only [receipt,Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases cb.exit with
    | raises => rfl
    | normal expr =>
      dsimp only
      rw [sequence,term_effect]
      cases t.term (bindArgs cb.params (.object link.target :: q.extra)) expr <;> rfl

end JsProof.Test262.ProxyPrototype.LinkFlow
