import FlowClassProxyLinkVars

/-! Object expressions thread allocations into the next operation.
    A wrapper keeps the registered handler and its target distinct. -/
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

def leaf (env : Env) : Leaf → Code V
  | .value v => .done v
  | .varRef x => resolve env x
  | .prototype x => .read fun s => fetch (s.prototypeOf env x) fun i => .done (.object i)
  | .plain => create dataObject
  | .array => emit World.emptyArray
  | .symbol => emit fun s => (.symbol s.symbols,{s with symbols := s.symbols+1})
  | .regex => create (({prototype := some regexProto} : Object).put
    (key "lastIndex") (.data (num 0) true false false))

theorem leaf_effect (env a s) : Flow.Linear.effect (leaf env a) s = s.evalLeaf env a := by
  cases a with
  | varRef x =>
    rw [leaf,resolve,Flow.Linear.effect,World.evalLeaf]
    cases s.resolve env x <;> rfl
  | prototype x =>
    rw [leaf,Flow.Linear.effect,World.evalLeaf]
    cases s.prototypeOf env x <;> rfl
  | _ => rfl

def read (i : ObjectId) (k : Key) : Code V :=
  insist (decide (i > regexProto)) <|
    (ordinary i).bind fun o =>
    fetch (o.own k) fun
    | .data v .. => .done v
    | _ => .blocked "missing own data property"

theorem read_effect (i k s) : Reads s (read i k) (s.own i k) := by
  unfold read World.own
  by_cases ok : i > regexProto
  · rw [insist,ite_eq_left (decide_eq_true ok)]
    rw [show (guard (i > regexProto) : Option Unit) = some () by unfold guard; rw [ite_eq_left ok]; rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply (ordinary_effect i s).bind
    intro o
    cases o.own k with
    | none => rfl
    | some d => cases d <;> rfl
  rw [insist,ite_eq_right (by rw [decide_eq_false ok]; decide)]
  rw [show (guard (i > regexProto) : Option Unit) = none by unfold guard; rw [ite_eq_right ok]; rfl]
  rfl

def base (env : Env) : Primary → Code V
  | .atom a => leaf env a
  | .literal k a => (leaf env a).bind fun v => create (dataObject.put (key k) (.fresh v))
  | .field x k => (idOf env x).bind fun i => read i k

theorem base_effect (env p s) : Flow.Linear.effect (base env p) s = s.primary env p := by
  cases p with
  | atom a => exact leaf_effect env a s
  | literal k a =>
    rw [base,sequence,leaf_effect,World.primary]
    cases s.evalLeaf env a <;> rfl
  | field x k =>
    rw [base,World.primary]
    apply (identity_effect env x s).then_do
    intro i
    have old := read_effect i k s
    unfold Reads at old
    rw [old]
    cases s.own i k <;> rfl

def term (env : Env) : Term → Code V
  | .simple p => base env p
  | .create p =>
    (base env p).bind fun v =>
    fetch (asProto v) fun proto =>
    .read fun t => insist (t.permitted proto) (create {prototype := proto})

theorem term_effect (env x s) : Flow.Linear.effect (term env x) s = s.term env x := by
  cases x with
  | simple => exact base_effect ..
  | create p =>
    rw [term,sequence,base_effect,World.term]
    cases s.primary env p with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      apply Reads.visit
      intro proto
      rw [Flow.Linear.effect]
      cases t.permitted proto <;> rfl

def register (h : Handler) : Code ObjectId := emit fun s => s.register h

def handler : Registration → Code ObjectId
  | .fresh h => register h
  | .existing x => (idOf [] x).bind fun i =>
    .read fun s => fetch (find i s.handlers) fun _ => .done i

theorem handler_effect (r s) : Flow.Linear.effect (handler r) s = s.handler r := by
  cases r with
  | fresh => rfl
  | existing x =>
    rw [handler,World.handler]
    apply (identity_effect [] x s).then_do
    intro i
    rw [Flow.Linear.effect]
    cases find i s.handlers <;> rfl

def wrap (r : Registration) : V → Code V
  | .object target => .read fun s =>
    insist (s.subject target) <|
    (handler r).bind fun h =>
    (add {}).bind fun i =>
    .read fun t =>
    .write {t with links := (i,⟨target,h⟩)::s.links} (.done (.object i))
  | _ => .blocked "invalid proxy target"

theorem wrap_effect (r v s) : Flow.Linear.effect (wrap r v) s = s.wrap v r := by
  cases v with
  | object i =>
    rw [wrap,Flow.Linear.effect]
    dsimp only [World.wrap]
    cases s.subject i with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,sequence,handler_effect]
      cases s.handler r <;> rfl
  | _ => rfl

end JsProof.Test262.ProxyPrototype.LinkFlow
