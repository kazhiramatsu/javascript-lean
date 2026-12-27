import Test262ProxyOriginSyntax

/-!
The target binding and the proxy's [[ProxyTarget]] denote a single ordinary
object. Resolved aliases see the same current descriptor and extensibility bit.
There are no edits to the proxy object itself in this fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
structure World where
  plan : Plan
  target : Object
  revoked : Bool := false
  saved : Option (Nat × Fields) := none
  deriving Repr

def Target.plain : Target → Bool
  | .ordinary .. => true
  | .callable _ => false

def Target.start : Target → Object
  | .ordinary bare ps =>
    ps.foldl (fun o entry => o.put entry.1 (.fresh entry.2))
      { prototype := if bare then none else some 0 }
  | .callable _ => {}  -- No ordinary descriptor operation is admitted on this branch.

def editTarget (o : Object) : Change → Option Object
  | .prevent => some { o with extensible := false }
  | .define k d => do
    let next ← Properties.validate o.extensible (o.own k) d
    return o.put k next

def World.change (s : World) (c : Change) : Option World := do
  guard (s.plan.target.plain && s.plan.binding.isSome)
  let updated ← editTarget s.target c
  return { s with target := updated }

def prepareTarget : World → List Change → Option World
  | s,[] => some s
  | s,c::cs => do prepareTarget (← s.change c) cs

def Plan.start (p : Plan) : Option World :=
  prepareTarget {plan := p, target := p.target.start} p.initial

def World.revoke (s : World) : Option World :=
  if s.plan.revocable then some { s with revoked := true } else none

inductive Lookup where
  | absent | invalid | callable (body : Body)
  deriving Repr

def Handler.lookup : Handler → Method → Lookup
  | .empty,_ => .absent
  | .data m,k => if m = k then .invalid else .absent
  | .method m b,k => if m = k then .callable b else .absent

def World.accepts (s : World) : Request → Bool
  | .apply false | .construct => !s.plan.target.plain
  | .apply true =>
    -- p.call() first reads Function.prototype.call through the live proxy.
    !s.plan.target.plain && !s.revoked &&
      match s.plan.handler.lookup .get with
      | .absent => true
      | _ => false
  | _ => s.plan.target.plain

-- When the set trap is absent, [[Set]] on the ordinary target uses the
-- proxy as Receiver. The supported receiver has no getOwnPropertyDescriptor
-- trap. Exclude the one inherited accessor in the pristine prototype chain.
-- Extensibility is deliberately NOT tested before DefineOwnProperty.
def forwarded (o : Object) (k : Key) (v : V) : Option Request :=
  match o.own k with
  | none =>
    if o.prototype.isSome && decide (k = key "__proto__") then none
    else some (.define k (.full (.fresh v)))
  | some (.data _ true ..) => some (.define k {value := some v})
  | _ => none

def fallback (s : World) : Request → Option Request
  | .write k v =>
    match s.plan.handler.lookup .getOwnPropertyDescriptor with
    | .absent => forwarded s.target k v
    | _ => none
  | _ => none

inductive Choice where
  | revoked (m : Method)
  | invalid (m : Method)
  | trap (op : Request) (b : Body)
  deriving Repr

def select (h : Handler) (op : Request) : Option Choice :=
  match h.lookup op.method with
  | .absent => none
  | .invalid => some (.invalid op.method)
  | .callable b => some (.trap op b)

def dispatch (s : World) (op : Request) : Option Choice :=
  if s.revoked then some (.revoked op.method)
  else
    match select s.plan.handler op with
    | some c => some c
    | none => do select s.plan.handler (← fallback s op)

def resolve (s : World) (op : Request) : Option Choice :=
  if s.accepts op then dispatch s op else none

inductive Resolves (s : World) (op : Request) : Choice → Prop where
  | revoked : s.accepts op = true → s.revoked = true → Resolves s op (.revoked op.method)
  | direct : s.accepts op = true → s.revoked = false → select s.plan.handler op = some c →
    Resolves s op c
  | forwarded : s.accepts op = true → s.revoked = false → select s.plan.handler op = none →
    fallback s op = some alt → select s.plan.handler alt = some c → Resolves s op c

theorem resolve_iff {s op c} : resolve s op = some c ↔ Resolves s op c := by
  constructor
  · intro ok
    cases valid : s.accepts op with
    | false => rw [resolve,valid] at ok; cases ok
    | true =>
      rw [resolve,valid,ite_eq_left rfl,dispatch] at ok
      cases revoked : s.revoked with
      | true => rw [revoked,ite_eq_left rfl] at ok; cases ok; exact .revoked valid revoked
      | false =>
        rw [revoked,ite_eq_right Bool.false_ne_true] at ok
        cases hit : select s.plan.handler op with
        | some picked => rw [hit] at ok; cases ok; exact .direct valid revoked hit
        | none =>
          rw [hit] at ok
          obtain ⟨alt,via,ok⟩ := unpack ok
          exact .forwarded valid revoked hit via ok
  · intro how
    cases how with
    | revoked valid off => rw [resolve,valid,ite_eq_left rfl,dispatch,off,ite_eq_left rfl]
    | direct valid on hit =>
      rw [resolve,valid,ite_eq_left rfl,dispatch,on,ite_eq_right Bool.false_ne_true,hit]
    | forwarded valid on absent via hit =>
      rw [resolve,valid,ite_eq_left rfl,dispatch,on,ite_eq_right Bool.false_ne_true,absent]
      exact repack via hit
end JsProof.Test262.ProxyOrigin
