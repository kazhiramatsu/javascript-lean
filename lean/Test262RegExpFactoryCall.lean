import Test262RegExpFactoryStart

/-! Function calls evaluate the same body twice in order. Each
return carries the identity from its own allocation. No parameter,
local binding or reference to this occurs in the body. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFactory
open Objects
open RegExpFunction (fn functionNode)
open RegExpModifier (createRx Entered entered)
open StringFlags (Realm)

def call (p : Program) (r : Realm) : Option (ObjectId × Realm) :=
  if (RegExpBirth.lookup p.name fn).check r.heap ∧ r.heap.node fn = some functionNode then do
    let (_,i,t) ← createRx r p.body
    return (i,t)
  else none

structure Called (p : Program) (r : Realm) (i : ObjectId) (t : Realm) : Prop where
  lookupFn : (RegExpBirth.lookup p.name fn).Read r.heap
  function : r.heap.node fn = some functionNode
  returned : ∃ q, Entered r p.body q i t

theorem called (ok : call p r = some (i,t)) : Called p r i t := by
  unfold call at ok
  split at ok
  next cond =>
    obtain ⟨⟨q,j,u⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨RegExpMatch.Lookup.read cond.1,cond.2,q,entered made⟩
  next => cases ok

def twice (p : Program) (r : Realm) : Option Realm := do
  let (i,u) ← call p r
  let (j,t) ← call p u
  if decide (i = j) = p.sameCall then some t else none

def Compared (p : Program) (r t : Realm) :=
  ∃ i j u, Called p r i u ∧ Called p u j t ∧
    t.heap.node i = some StringFlags.literal ∧ t.heap.node j = some StringFlags.literal ∧
    i ≠ j ∧ p.sameCall = false

theorem compared (ok : twice p r = some t) : Compared p r t := by
  obtain ⟨⟨i,u⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,v⟩,right,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next agrees =>
    cases done
    have one := called left
    have two := called right
    obtain ⟨_,a⟩ := one.returned
    obtain ⟨_,b⟩ := two.returned
    have ne : i ≠ j := by
      intro eq
      have was := a.receiver
      rw [eq,b.fresh] at was
      cases was
    exact ⟨i,j,u,one,two,b.frame _ _ a.receiver,b.receiver,ne,agrees.symm.trans
      (decide_eq_false ne)⟩
  next => cases done

end JsProof.Test262.RegExpFactory
