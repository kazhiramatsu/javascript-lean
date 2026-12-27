import Test262DescriptorVerify

/-! The standalone functions in propertyHelper.js observe the actual
receiver. In a writable check the key used for readback can differ from
the key used for the write. Successful probes write the old value through
the setter or delete a new own property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

def checkValue (h : Store) (expr : Expr) : Option (V × Store) := do
  let (.normal x,t) ← eval h expr | none
  return (x,t)

def optionalArgument (h : Store) : Option Expr → Option (Option V × Store)
  | none => some (none,h)
  | some e => do
    let (v,t) ← checkValue h e
    return (some v,t)

def readKey (h : Store) (i : ObjectId) (k : Key) : Option (V × Store) := do
  guard (accessible h i k)
  let (.normal result,t) ← get invoke h i k (.object i) h.nodes.length | none
  return (result,t)

def tryWrite (h : Store) (i : ObjectId) (k : Key) (v : V) : Option Store := do
  let (result,t) ← writeMember h i k v
  match result with
  | .normal _ | .typeError => return t
  | .throwValue _ => none

def undoWrite (h : Store) (i : ObjectId) (k : Key) (had : Bool) (old : V) : Option Store := do
  if had then
    let (.normal _,t) ← writeMember h i k old | none
    return t
  let (.normal _,t) ← Test262.Properties.delete h i k | none
  return t

def trialValue (h : Store) (i : ObjectId) (k : Key) (old : V) : Option V → Option V
  | none => selectTrial h i k old
  | some v => some v

def writeCheck (h : Store) (i : ObjectId) (k read : Key) (had : Bool) (value : Option V) :
    Option (Bool × Store) := do
  let (old,a) ← readKey h i k
  let proposed ← trialValue a i k old value
  let b ← tryWrite a i k proposed
  let (seen,c) ← readKey b i read
  if Test262.Properties.same seen proposed then
    return (true,← undoWrite c i k had old)
  return (false,c)

def isWritable : Descriptor → Bool
  | .data _ writable .. => writable
  | .accessor .. => false

def inspectProbe (op : Probe) (h : Store) (obj key arg : V) (extra : Option V) : Option Store := do
  let i ← receiver h obj
  let k ← asKey key
  guard (accessible h i k)
  let o ← h.node i
  match op with
  | .equal =>
    let (read,t) ← readKey h i k
    guard (Test262.Properties.same read arg)
    return t
  | .writable flag =>
    let other := Objects.Properties.truthy arg
    let read ← if other then asKey arg else some k
    let desc := o.own k
    guard (other || desc.any (fun d => isWritable d == flag))
    let (changed,t) ← writeCheck h i k read desc.isSome extra
    guard (changed == flag)
    return t
  | .enumerable flag =>
    let d ← o.own k
    guard (d.enumerable == flag)
    guard ((← enumerable h i k) == flag)
    return h
  | .configurable flag =>
    let d ← o.own k
    guard (d.configurable == flag)
    let (deleted,t) ← configurable h i k
    guard (deleted == flag)
    return t

def runProbe (h : Store) (op : Probe) (obj key arg : Expr) (extra : Option Expr) :
    Option Store := do
  let (v,a) ← checkValue h obj
  let (k,b) ← checkValue a key
  let (d,c) ← checkValue b arg
  let (value,u) ← optionalArgument c extra
  inspectProbe op u v k d value

end JsProof.Test262.DescriptorScripts
