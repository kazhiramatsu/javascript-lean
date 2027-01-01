import FlowClassProxyOriginSetup
import FlowClassLinearGuard

/-! Resolve a proxy method before dispatch. Only an absent direct
    method may enter forwarding. Ordinary assignment checks the
    getOwnPropertyDescriptor trap before trying defineProperty. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyOrigin.OriginFlow
open Objects
open GeneratorMeta (V key)
open Flow.Linear (effect machine sequence fetch insist lookup test)
open Flow.Linear.Commands (receipt)

def proposed : Request → Code Request
  | .write k v =>
    .read fun s =>
    match s.plan.handler.lookup .getOwnPropertyDescriptor with
    | .absent => .read fun t => fetch (forwarded t.target k v) .done
    | _ => .blocked "intercepted own descriptor"
  | _ => .blocked "no forwarding path"

theorem proposed_effect (op s) :
    effect (proposed op) s = (fallback s op).map fun alt => (alt,s) := by
  cases op <;> try rfl
  case write k v =>
    rw [proposed,effect,fallback]
    cases s.plan.handler.lookup .getOwnPropertyDescriptor with
    | absent => rw [effect]; cases forwarded s.target k v <;> rfl
    | _ => rfl

def method (op : Request) : Code (Option Choice) :=
  .read fun s =>
  match s.plan.handler.lookup op.method with
  | .absent => .done none
  | .invalid => .done (some (.invalid op.method))
  | .callable b => .done (some (.trap op b))

theorem looked (op s) :
    effect (method op) s = some (select s.plan.handler op,s) := by
  rw [method,effect,select]
  cases s.plan.handler.lookup op.method <;> rfl

def forward (op : Request) : Code Choice :=
  (proposed op).bind fun alt =>
  (method alt).bind fun result => fetch result .done

theorem forward_effect (op s) :
    effect (forward op) s =
      (fallback s op >>= select s.plan.handler).map fun c => (c,s) := by
  rw [forward,sequence,proposed_effect]
  cases fallback s op with
  | none => rfl
  | some alt =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,looked]
    cases select s.plan.handler alt <;> rfl

def route (op : Request) : Code Choice :=
  .read fun h =>
  insist (h.accepts op) <|
  .read fun s =>
  if s.revoked then .done (.revoked op.method)
  else (method op).bind fun
    | some c => .done c
    | none => forward op

theorem routed (op s) :
    effect (route op) s = (resolve s op).map fun choice => (choice,s) := by
  rw [route,effect,insist,resolve]
  cases s.accepts op with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,effect,dispatch]
    cases s.revoked with
    | true => rfl
    | false =>
      rw [ite_eq_right (by decide),ite_eq_right (by decide),sequence,looked]
      cases select s.plan.handler op with
      | some => rfl
      | none => exact forward_effect op s

theorem resolved {op s c t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (route op) s)
      (Flow.VM.start (.done c) t) ↔ Resolves s op c ∧ s = t := by
  rw [Flow.VM.execution_iff,Flow.Linear.returning (routed op s),resolve_iff]

theorem revoked_before_lookup {s : World} {op : Request}
    (accepted : s.accepts op = true) (dead : s.revoked = true) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (route op) s)
      (Flow.VM.start (.done (.revoked op.method)) s) :=
  resolved.mpr ⟨.revoked accepted dead,rfl⟩

end JsProof.Test262.ProxyOrigin.OriginFlow
