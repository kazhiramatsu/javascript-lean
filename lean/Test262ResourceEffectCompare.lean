import Test262ResourceEffectClose

/-! Read both operands from the post-disposal heap. Compare only dense arrays, accounting for allocation of the expected literal and checking every own element. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

def same (f : Frame) (a b : Source) : Option Frame := do
  let left ← source f.env f.heap a
  let right ← source f.env f.heap b
  guard (left = right)
  return f

theorem identical {f a b u} (ok : same f a b = some u) :
    f = u ∧ ∃ v, source f.env f.heap a = some v ∧ source f.env f.heap b = some v := by
  obtain ⟨x,left,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,right,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,eq,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  cases (show x = y from gate.mp eq)
  exact ⟨rfl,x,left,right⟩

def scalar : V → Bool
  | .primitive _ => true
  | _ => false

def values (f : Frame) : List Source → Option (List V)
  | [] => some []
  | x :: rest => do
    let a ← source f.env f.heap x
    return a :: (← values f rest)

inductive Computed (f : Frame) : List Source → List V → Prop where
  | nil : Computed f [] []
  | cons : source f.env f.heap x = some v → Computed f xs vs → Computed f (x::xs) (v::vs)

theorem computed {f xs vs} (ok : values f xs = some vs) :
    Computed f xs vs := by
  induction xs generalizing vs with
  | nil => cases ok; exact .nil
  | cons x rest ih =>
    obtain ⟨v,item,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨us,more,last⟩ := Assign.bind_some_iff.mp tail
    cases last
    exact .cons item (ih more)

/-- compareArray observes identity at each position. The deepEqual
fragment only admits a dense array of scalar values. -/
def compare (f : Frame) (deep : Bool) (x : String) (expected : List Source) : Option Frame := do
  let i ← ref f.env f.heap x
  let vs ← values f expected
  guard (!deep || vs.all scalar)
  let (_,h) ← makeArray f.heap vs
  let o ← f.heap.node i
  guard (o.prototype = some 31)
  guard (Arrays.lengthOf o = some (vs.length,true))
  guard (Log.dense 0 vs o)
  return {f with heap := h}

theorem compared {f deep x xs u} (ok : compare f deep x xs = some u) :
    ∃ i vs o j arr, ref f.env f.heap x = some i ∧ f.heap.node i = some o ∧ i ≠ j ∧
      f.heap.node j = none ∧ u.heap.node j = some arr ∧
      Arrays.literal (some 31) (vs.map some) = some arr ∧
      values f xs = some vs ∧ (!deep || vs.all scalar) = true ∧
      o.prototype = some 31 ∧ Arrays.lengthOf o = some (vs.length,true) ∧
      ∀ n v, Log.element vs n = some v → o.own (Assign.indexKey n) = some (.fresh v) := by
  obtain ⟨i,owner,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨vs,vals,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,safe,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,h⟩,alloc,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨j,arr,made,_,fresh,live,_⟩ := array_fresh alloc
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,proto,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,len,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,present,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have distinct : i ≠ j := by
    intro h
    cases h
    rw [node] at fresh
    cases fresh
  refine ⟨i,vs,o,j,arr,owner,node,distinct,fresh,live,made,vals,gate.mp safe,
    gate.mp proto,gate.mp len,?_⟩
  intro n a hit
  simpa only [Nat.zero_add] using Log.present (gate.mp present) n a hit

end JsProof.Test262.ResourceEffect
