import Test262IteratorProxyFieldWrite

/-! The comparison and the postfix update have separate property
reads. The update stores the incremented value but produces the value
from the second read. Exhaustion skips the second read and all writes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyField
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrap (Graph)
open IteratorTrace (Cell Memory Response root arrayProto allocate stuck data)
open IteratorInputs (userNext callback)
open IteratorResult (valueKey)
open IteratorProxyMap (object handler)
open JsProof.Test262.Compound.ArithmeticNumber (sum)

def literal (n : Nat) : Object := {prototype := some root,properties :=
  [(Keyed.Constructor.nextKey,.fresh (.object userNext)),
    (valueKey,.fresh (.primitive (.number (.ofNat n))))]}

def setup (n : Nat) : Option (Graph × Memory) := do
  let (log,t) := IteratorProxyMap.initial.allocate (Arrays.build (some arrayProto) 0 [])
  let (i,u) := t.allocate (literal n)
  let (.normal true,v) ← Prototypes.set u i (some IteratorPlan.iterProto) | none
  return handler log i v

theorem started {n g h} (ok : setup n = some (g,h)) :
    ∃ log t i u v,
      IteratorProxyMap.initial.allocate (Arrays.build (some arrayProto) 0 []) = (log,t) ∧
      t.allocate (literal n) = (i,u) ∧
      Prototypes.Modified u i (some IteratorPlan.iterProto) (.normal true,v) ∧
      handler log i v = (g,h) := by
  unfold setup at ok
  obtain ⟨_,set,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next eq =>
    cases eq
    exact ⟨_,_,_,_,_,rfl,rfl,Prototypes.set_sound set,(Option.some.inj rest)⟩
  · cases rest

def num (n : Number) := Objects.Value.primitive (.number n)

def retrieve (nested : Bool) (g : Graph) (h : Memory) :=
  Proxies.get (proxy nested g) IteratorInputs.hooks.call h g.proxy valueKey (.object g.proxy)

def store (nested : Bool) (g : Graph) (h : Memory) (v : Number) :=
  Proxies.set (proxy nested g) IteratorInputs.hooks.call h g.proxy valueKey (num v) (.object g.proxy)

def advance (nested : Bool) (g : Graph) (limit : Nat) (h : Memory) : Option Response := do
  let (.normal (.primitive (.number start)),t) ← retrieve nested g h | none
  if start.lt (.ofNat limit) then
    let (.normal (.primitive (.number old)),u) ← retrieve nested g t | none
    let value ← sum old (.ofNat 1)
    let (.normal true,z) ← store nested g u value | none
    return allocate z (object false (num old))
  else return allocate t (object true .undef)

inductive Advanced (nested : Bool) (g : Graph) (limit : Nat) (h : Memory) : Response → Prop where
  | exhausted :
      retrieve nested g h = some (.normal (num start),t) → start.lt (.ofNat limit) = false →
      Advanced nested g limit h (allocate t (object true .undef))
  | yieldValue :
      retrieve nested g h = some (.normal (num start),t) → start.lt (.ofNat limit) = true →
      retrieve nested g t = some (.normal (num old),u) → sum old (.ofNat 1) = some value →
      store nested g u value = some (.normal true,z) →
      Advanced nested g limit h (allocate z (object false (num old)))

theorem advanced {nested g limit h out} (ok : advance nested g limit h = some out) :
    Advanced nested g limit h out := by
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next eq =>
    cases eq
    split at rest
    next hit =>
      obtain ⟨_,second,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next eq =>
        cases eq
        obtain ⟨_,added,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨_,put,rest⟩ := Assign.bind_some_iff.mp rest
        split at rest
        next eq =>
          cases eq
          cases rest
          exact .yieldValue first hit second added put
        · cases rest
      · cases rest
    next no =>
      cases rest
      exact .exhausted first (Bool.eq_false_iff.mpr no)
  · cases rest

def boundTarget (g : Graph) (limit : Nat) : BoundForward.Call Cell := fun h fn self args => do
  let .object id := self | none
  guard (decide (fn = userNext ∧ id ≠ g.proxy ∧ args = []))
  advance true (IteratorProxyMap.graph g.relay.log g.target id) limit h

def invoke (g : Graph) (limit : Nat) (h : Memory) (fn : ObjectId)
    (self : V) (args : List V) : Option Response := do
  let b ← IteratorRelay.binding h fn
  b.invoke (boundTarget g limit) h self args

theorem forwarded {g limit h fn self args out} (ok : invoke g limit h fn self args = some out) :
    ∃ id, IteratorRelay.binding h fn = some ⟨userNext,.object id,[]⟩ ∧
      id ≠ g.proxy ∧ args = [] ∧
      Advanced true (IteratorProxyMap.graph g.relay.log g.target id) limit h out := by
  obtain ⟨⟨target,receiver,vs⟩,lookup,done⟩ := Assign.bind_some_iff.mp ok
  rw [BoundForward.forwarded] at done
  cases receiver with
  | object id =>
    obtain ⟨_,test,ran⟩ := Assign.bind_some_iff.mp done
    obtain ⟨fnEq,fresh,empty⟩ := of_decide_eq_true (guarded test)
    cases vs with
    | nil =>
      change target = userNext at fnEq
      rw [fnEq] at lookup
      exact ⟨id,lookup,fresh,empty,advanced ran⟩
    | cons => cases empty
  | _ => cases done

def calls (g : Graph) (limit : Nat) : Calls Cell := fun fn self args h =>
  if fn = callback then
    match self,args with
    | .primitive .undef,[v,.primitive (.number _)] => (.normal v,h)
    | _,_ => stuck h
  else (invoke g limit h fn self args).getD (stuck h)

def hooks (g : Graph) (limit : Nat) : Assignment.Closing.Hooks Cell :=
  ⟨calls g limit,fun h id => decide (id = callback) || (IteratorRelay.binding h id).isSome⟩

end JsProof.Test262.IteratorProxyField
