import Test262IteratorProxyMapBind

/-! Bound calls have no supplied positional arguments. next can fail
before publishing its result. The mapper receives a value and an index.
return appends to the shared log before creating the final object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyMap
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response root allocate stuck data)
open IteratorTrap (Graph)
open IteratorRelay (binding)
open IteratorInputs (userNext callback)
open IteratorClosure (userReturn)
open IteratorResult (doneKey valueKey)

structure Body where
  input : Nat
  sourceError : Option Text
  mapperError : Option Text
  closeText : Text
  deriving Repr, Lean.ToExpr

def object (done : Bool) (v : V) : Object := {prototype := some root,properties :=
  [(doneKey,.fresh (.primitive (.flag done))),(valueKey,.fresh v)]}

def advance (b : Body) (h : Memory) : Response :=
  match b.sourceError with
  | some e => (.throwValue (.primitive (.text e)),h)
  | none => allocate h (object false (.primitive (.number (.ofNat b.input))))

def leave (g : Graph) (b : Body) (h : Memory) : Option Response := do
  let t ← Iteration.Append.push h g.relay.log [.primitive (.text b.closeText)]
  return allocate t (object true .undef)

theorem closing {g b h z} (ok : leave g b h = some z) :
    ∃ o n t, h.node g.relay.log = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      Iteration.Append.Executes h (ArrayEnds.insert g.relay.log n n
        [.primitive (.text b.closeText)]).script t ∧ z = allocate t (object true .undef) := by
  obtain ⟨t,push,done⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,n,node,len,_,written⟩ := Iteration.Append.plan push
  exact ⟨o,n,t,node,len,written,(Option.some.inj done).symm⟩

def user (g : Graph) (b : Body) : BoundForward.Call Cell := fun h id self args => do
  let .object receiver := self | none
  guard (decide (receiver ≠ g.proxy ∧ args = []))
  if id = userNext then return advance b h
  if id = userReturn then leave g b h else none

def invoke (g : Graph) (b : Body) (h : Memory) (fn : ObjectId)
    (self : V) (args : List V) : Option Response := do
  let bound ← binding h fn
  bound.invoke (user g b) h self args

theorem forwarded {g b h fn self args z} (ok : invoke g b h fn self args = some z) :
    ∃ bound, binding h fn = some bound ∧
      user g b h bound.target bound.receiver (bound.args ++ args) = some z := by
  obtain ⟨bound,read,called⟩ := Assign.bind_some_iff.mp ok
  exact ⟨bound,read,BoundForward.forwarded.mp called⟩

def mapper (b : Body) (h : Memory) (v : V) : Response :=
  match b.mapperError with
  | none => (.normal v,h)
  | some e => (.throwValue (.primitive (.text e)),h)

def call (g : Graph) (b : Body) : Calls Cell := fun fn self args h =>
  if fn = callback then
    match self,args with
    | .primitive .undef,[v,.primitive (.number _)] => mapper b h v
    | _,_ => stuck h
  else (invoke g b h fn self args).getD (stuck h)

def hooks (g : Graph) (b : Body) : Assignment.Closing.Hooks Cell :=
  ⟨call g b,fun h id => decide (id = callback) || (binding h id).isSome⟩

theorem user_callback (g : Graph) (b : Body) (h : Memory) (v : V) (index : Nat) :
    (hooks g b).call callback .undef [v,.primitive (.number (.ofNat index))] h = mapper b h v := by
  unfold hooks call
  dsimp only
  rw [ite_eq_left rfl]
  rfl

end JsProof.Test262.IteratorProxyMap
