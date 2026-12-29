import Test262DescriptorBagSeed

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DescriptorBag
open BoundInvocation (Input Reader)

def boolean : Reader Bool
  | .word "true" :: rest => some (true,rest)
  | .word "false" :: rest => some (false,rest)
  | _ => none

def attributes : Reader (Bool × Option Bool)
  | .comma :: .word "enumerable" :: .colon :: ts => do
    let (flag,more) ← boolean ts
    match more with
    | .comma :: .word "configurable" :: .colon :: tail => do
      let (c,rest) ← boolean tail
      return ((flag,some c),rest)
    | _ => return ((flag,none),more)
  | _ => none

def definition (result : Option String) : Reader Init
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (b,.rc :: rest) ← getter result ts | none
    let ((e,c),after) ← attributes rest
    return (.getter b e c,after)
  | .word "value" :: .colon :: ts => do
    let (p,rest) ← product ts
    let ((e,c),after) ← attributes rest
    return (.data p e c,after)
  | _ => none

def item (origin : Origin) (subject : String) (result : Option String) : Reader Item
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word name ::
      .comma :: .str k :: .comma :: .lc :: ts => do
    guard (decide (name = subject) && openName origin k)
    let (d,.rc :: .rp :: .semi :: tail) ← definition result ts | none
    return (⟨k,d⟩,tail)
  | .word x :: .dot :: .word prop :: .eq :: ts => do
    let k := Assignments.ascii prop
    guard (decide (x = subject) && openName origin k)
    let (p,.semi :: more) ← product ts | none
    return (⟨k,.write p⟩,more)
  | _ => none

def sequence (o : Origin) (subject : String) (flag : Option String) : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,ts => do
    if let some (x,rest) := item o subject flag ts then
      let (more,tail) ← sequence o subject flag n rest
      return (x :: more,tail)
    return ([],ts)

def derive (ctx : Context) : Reader (String × Option (List Item))
  | .word "var" :: .word ctor :: .eq :: .word "function" :: .lp :: .rp :: .lc :: .rc ::
      .semi :: .word name :: .dot :: .word "prototype" :: .eq :: .word parent :: .semi ::
      .word "var" :: .word childName :: .eq :: .word "new" :: .word called ::
      .lp :: .rp :: .semi :: ts => do
    let .fresh .plain := ctx.origin | none
    guard (BoundInvocation.distinct (childName :: ctor :: ctx.bindings))
    guard (parent == ctx.bag && ctor == name && ctor == called)
    let (extra,tail) ← sequence ctx.origin childName ctx.flag 24 ts
    return ((childName,some extra),tail)
  | ts => some ((ctx.bag,none),ts)

def plan (ctx : Context) (ts : Input) : Option (Plan × Input) := do
  let (items,more) ← sequence ctx.origin ctx.bag ctx.flag 24 ts
  guard (!items.isEmpty)
  let ((subject,child),tail) ← derive ctx more
  let .word "Object" :: .dot :: .word "defineProperties" :: .lp :: .word obj ::
    .comma :: .word src :: .rp :: .semi :: rest := tail | none
  guard (obj == ctx.destination && src == subject)
  return (⟨ctx.origin,items,child⟩,rest)

end JsProof.Test262.DescriptorBag
