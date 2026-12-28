import Test262SuppressionRemote
import ObjectArrayIteratorBody

/-! Create one target, then a distinct handler and Proxy for every array value. Consume the final iterator result and retain all effects on the shared heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open Iteration

inductive Item where
  | prototype
  | atom (v : Message)
  deriving Repr, Lean.ToExpr

def buildList : List Item → World → Option (List V × World)
  | [],h => some ([],h)
  | e::es,h => do
    let (v,t) ← match e with
      | .prototype => do
        expect h 2 "SuppressedError" (.object 38)
        pure (← read h 38 "prototype",h)
      | .atom m => restricted h m
    let (vs,u) ← buildList es t
    return (v::vs,u)

def visit (target : ObjectId) (v : V) (h : World) : Option World := do
  let (p,t) ← makeTrap h target (.lexical v)
  let (i,t) ← callTrap p none t
  let q ← ResourceConstruct.parent .sync t i
  expect t 2 "SuppressedError" (.object 38)
  expect t 38 "prototype" q
  return t

def layout : Indexed.Layout := ⟨0,31⟩
def startLoop (h : World) (xs : List Item) : Option (List V × ObjectId × Indexed.World Slots) := do
  let (values,u) ← buildList xs h
  let arr ← Arrays.literal (some 31) (values.map some)
  let (id,u) := u.allocate arr
  expect u 2 "Function" (.object 26)
  let (f,u) := ResourceNewTarget.allocateCtor u 1 0 true
  return (values,f,Indexed.start u id .value)

def loop (h : World) (xs : List Item) : Option World := do
  let (vs,f,w) ← startLoop h xs
  let t ← ArrayBody.drain layout (visit f) vs w
  return t.heap

theorem walked {h xs t} (ok : loop h xs = some t) :
    ∃ vs f w u, startLoop h xs = some (vs,f,w) ∧
      ArrayBody.Walk layout (visit f) vs w u ∧ u.cursor.source = none ∧ t = u.heap := by
  obtain ⟨⟨vs,f,w⟩,made,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,done,last⟩ := Assign.bind_some_iff.mp r
  have steps := ArrayBody.drained done
  cases last
  exact ⟨_,_,_,_,made,steps,steps.exhausted,rfl⟩

theorem visited {f v h t} (ok : visit f v h = some t) :
    ∃ p u i q, makeTrap h f (.lexical v) = some (p,u) ∧
      callTrap p none u = some (i,t) ∧ ResourceConstruct.parent .sync t i = some q ∧
      Reads .sync t 38 "prototype" q := by
  obtain ⟨⟨p,u⟩,made,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,z⟩,used,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨q,parent,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,_,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,hit,last⟩ := Assign.bind_some_iff.mp r
  cases last
  exact ⟨_,_,_,_,made,used,parent,expected hit⟩

end JsProof.Test262.Suppression
