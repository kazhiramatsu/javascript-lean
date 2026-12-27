import Test262DescriptorRealm

/-! Array receivers use their exotic DefineOwnProperty and length
rules. A failed shrink can change the array. Reflect reports a Boolean
in that case. A RangeError or conversion error propagates through either
method. Fresh wrappers and arrays containing only primitive data use
stable conversions whose two invocations have identical outcomes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

open Objects.Properties

def changed (h : Store) (i : ObjectId) (result : Bool × Object) : Outcome State Bool :=
  (.normal result.1,h.setNode i result.2)

def changeArrayLength (h : Store) (i : ObjectId) (o : Object)
    (old : Nat) (w : Bool) (d : Fields) : Option (Outcome State Bool) := do
  match d.value with
  | none => return changed h i (Arrays.ordinary o d)
  | some (.symbol _) | some (.primitive (.big _)) => return (.typeError,h)
  | some v =>
    let input ← match v with
      | .primitive value => some value
      | .object j => convertObject h j
      | .symbol _ => none
    let num ← ArrayScripts.primitiveNumber input
    match Arrays.fromNumber o old w d num with
    | none => return (rangeError h).map (fun _ => false)
    | some result => return changed h i result

def defineArray (h : Store) (i : ObjectId) (k : Key) (d : Fields) : Option (Outcome State Bool) := do
  let o ← h.node i
  let (n,w) ← Arrays.lengthOf o
  if k = Assign.lengthKey then changeArrayLength h i o n w d
  else
    match Arrays.element o n w k d with
    | none => return (.normal false,h)
    | some t => return (.normal true,h.setNode i t)

def applyFields (m : Method) (h : Store) (i : ObjectId) (k : Key) (d : Fields) :
    Option (Outcome State V) := do
  guard (accessible h i k)
  if !h.extra.arrays.contains i then applyOne m h i k d
  else
    let result ← defineArray h i k d
    result.bind fun b t => some (m.result i b,t)

def commitFields (i : ObjectId) (h : Store) : Entries → Option (Outcome State V)
  | [] => some (.normal (.object i),h)
  | (key,d) :: rest => do
    let applied ← applyFields .object h i key d
    applied.bind fun _ t => commitFields i t rest

-- An indexed setter is invoked with the original receiver. The
-- remaining branches are data writes on an unmodified Array prototype.
def writeArray (h : Store) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Bool) := do
  let o ← h.node i
  let (n,w) ← Arrays.lengthOf o
  if k = Assign.lengthKey then
    if !w then return (.normal false,h)
    changeArrayLength h i o n w { value := some v }
  else
    match o.own k with
    | some (.accessor ..) => set invoke h i k v (.object i) h.nodes.length
    | _ => return changed h i (Arrays.writeElement o n w k v)

def writeMember (h : Store) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Bool) := do
  guard (accessible h i k)
  if h.extra.arrays.contains i then writeArray h i k v
  else set invoke h i k v (.object i) h.nodes.length

end JsProof.Test262.DescriptorScripts
