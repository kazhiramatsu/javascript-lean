import Test262ProxyEffectsSyntax

/-!
Only a single handler trap is admitted. Edits to the named target, changes
by the trap and mutations of an unrelated binding have disjoint effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Raw where
  | scalar (v : V)
  | keys (items : List V)
  | own (proposal : Option Descriptor)
  deriving Repr

inductive Data where
  | scalar (v : V)
  | names (keys : List Text)
  | descriptor (d : Descriptor)
  deriving Repr

def Data.own : Option Descriptor → Data
  | none => .scalar .undef
  | some d => .descriptor d

structure World where
  strict : Bool
  plan : Plan
  target : Object
  otherClosed : Bool := false
  count : Nat := 0
  marked : Bool := false
  saved : Option (String × Data) := none
  deriving Repr

-- Accessor identities are abstract tokens for presence checks. No repeated
-- definition of a getter or setter over an existing property is admitted.
def edit (o : Object) (c : Change) : Option Object := do
  match c with
  | .prevent => ProxyOrigin.editTarget o c
  | .define k d =>
    guard (!d.accessor || (o.own k).isNone)
    ProxyOrigin.editTarget o c

def update : Object → List Change → Option Object
  | o,[] => some o
  | o,c :: cs => do update (← edit o c) cs

def Plan.start (p : Plan) (strict : Bool) : Option World := do
  let target ← update p.target.start p.initial
  return { strict, plan := p, target }

def World.track (s : World) : Option V :=
  match s.plan.register with
  | .counter _ => some (num s.count)
  | .flag _ => some (if s.marked then flag true else .undef)
  | _ => none

def World.change (s : World) (changes : List Change) : Option World := do
  let target ← update s.target changes
  return {s with target}

def World.record (s : World) (c : Change) : Option World := do
  guard (s.count < 9007199254740991)
  let target ← edit s.target c
  return {s with target, count := s.count + 1}

def Before.run (s : World) (op : Operation) : Before → Option World
  | .quiet => some s
  | .mark => some {s with marked := true}
  | .preventCount => s.record .prevent
  | .defineCount d => do
    let k ← op.key?
    s.record (.define k d)

def Reply.evaluate (o : Object) (op : Operation) : Reply → Option Raw
  | .scalar v => some (.scalar v)
  | .keys xs => some (.keys xs)
  | .descriptor d => some (.own (some d.complete))
  | .extensible numeric =>
    some (.scalar (if numeric then num (if o.extensible then 1 else 0) else flag o.extensible))
  | .currentOwn => do return .own (o.own (← op.key?))
  | .localOwn t changes key => do
    let tmp ← update t.start changes
    let chosen ← key <|> op.key?
    return .own (tmp.own chosen)

def call (s : World) (op : Operation) : Option (Raw × World) := do
  guard (decide (s.plan.trap.method = op.method))
  let t ← s.plan.trap.before.run s op
  let value ← s.plan.trap.reply.evaluate t.target op
  return (value,t)

inductive Called (s : World) (op : Operation) : Raw × World → Prop where
  | trap : s.plan.trap.method = op.method → s.plan.trap.before.run s op = some t →
    s.plan.trap.reply.evaluate t.target op = some v → Called s op (v,t)

theorem call_iff {s op out} : call s op = some out ↔ Called s op out := by
  rw [call]
  constructor
  · intro ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨t,write,ok⟩ := unpack ok
    obtain ⟨v,returns,ok⟩ := unpack ok
    cases ok
    exact .trap (of_decide_eq_true (guarded same)) write returns
  · intro ran
    cases ran with
    | trap same write returns =>
      have eq := decide_eq_true same
      have ok : (guard (decide (s.plan.trap.method = op.method)) : Option Unit) = some () := by
        rw [eq]; rfl
      refine repack ok ?_
      refine repack write ?_
      exact repack returns rfl
end JsProof.Test262.ProxyEffects
