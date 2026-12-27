import Test262DescriptorEval

/-! Observable checks used by the pinned propertyHelper.js on ordinary
objects. Membership respects shadowing even for non-enumerable properties.
The writable trial reads back the assigned value and undoes a successful
write. Configurability is observed after a real delete. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

open Objects.Properties

def visible (o : Object) (seen : List Key) (k : Key) : Bool :=
  match k with
  | .symbol _ => false
  | .string _ => !seen.contains k && (o.own k).any Descriptor.enumerable

def keys (h : Store) (i : ObjectId) (seen : List Key) : Nat → Option (List Key)
  | 0 => none
  | fuel+1 => do
    let o ← h.node i
    let own := o.ownKeys.filter (visible o seen)
    match o.prototype with
    | some parent => return own ++ (← keys h parent (o.ownKeys ++ seen) fuel)
    | none => return own

def enumerable (h : Store) (i : ObjectId) (key : Key) : Option Bool := do
  let o ← h.node i
  let check ← match key with
    | .symbol _ => some true
    | .string _ => do return (← keys h i [] h.nodes.length).contains key
  return check && (o.own key).any Descriptor.enumerable

def visit (loopVar flag : String) (name : Text) (h : Store) : Key → Store
  | .symbol _ => h
  | .string key =>
    let t := bindName h loopVar (.primitive (.text key))
    if key == name then bindName t flag (boolean true) else t

def enumerate (h : Store) (x obj : String) (name : Text) (flag : String) : Option Store := do
  let _ ← lookup h flag
  let i ← receiver h (← lookup h obj)
  let names ← keys h i [] h.nodes.length
  return names.foldl (visit x flag name) h

def move (n : Int) := if n ≤ 0 then n+1 else n-1

def trial : V → Option V
  | .primitive (.number n) => do
    if !n.isFinite then return .primitive (.number .posZero)
    let z ← CallbackScripts.integer n
    return .primitive (.number (.ofInt (move z)))
  | .primitive (.big z) => some (.primitive (.big (move z)))
  | old =>
    let unlikely := Objects.Value.primitive (.text (Assignments.ascii "unlikelyValue"))
    if Test262.Properties.same old unlikely then
      some (.primitive (.text (Assignments.ascii "unlikelyValue2")))
    else some unlikely

def selectTrial (h : Store) (i : ObjectId) (k : Key) (old : V) : Option V := do
  if h.extra.arrays.contains i && k == Assign.lengthKey then
    let .primitive (.number n) := old | none
    let length ← Arrays.asLength n
    return .primitive (.number (.ofNat (length+1)))
  trial old

-- A data property's current value is read again immediately before
-- attempting the assignment. The Boolean comes from SameValue.
def writable (h : Store) (i : ObjectId) (k : Key) : Option (Bool × Store) := do
  let (.normal old,t) ← get invoke h i k (.object i) h.nodes.length | none
  let new ← selectTrial t i k old
  let (.normal _,changed) ← writeMember t i k new | none
  let (.normal observed,u) ← get invoke changed i k (.object i) changed.nodes.length | none
  if Test262.Properties.same observed new then
    let (.normal true,restored) ← writeMember u i k old | none
    return (true,restored)
  return (false,u)

def configurable (h : Store) (i : ObjectId) (k : Key) : Option (Bool × Store) := do
  let (.normal _,t) ← Test262.Properties.delete h i k | none
  let o ← t.node i
  return ((o.own k).isNone,t)

def restore (h : Store) (i : ObjectId) (k : Key) (d : Descriptor) : Option Store := do
  let (.normal _,t) ← applyFields .object h i k (.full d) | none
  return t

end JsProof.Test262.DescriptorScripts
