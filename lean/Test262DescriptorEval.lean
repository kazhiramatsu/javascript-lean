import Test262DescriptorOperations

/-! Expressions preserve source order. Each subexpression hands its
resulting heap to the next one only on normal completion. Failed writes
and deletions throw in strict code. Sloppy code preserves a rejected
write's right-hand value and the actual Boolean returned by deletion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

def extendLiteral (h : Store) (obj : V) (key : Text) (value : V) : Option (Outcome State V) := do
  let i ← receiver h obj
  let o ← h.node i
  return (.normal obj,h.setNode i (o.put (.string key) (.fresh value)))

def localFunction (h : Store) (x : String) : Option (ObjectId × Body) := do
  let .object f ← lookup h x | none
  return (f,← functionAt h f)

def construct (h : Store) (x : String) : Option (Outcome State V) := do
  let (f,.empty) ← localFunction h x | none
  let fn ← h.node f
  let .data proto .. ← fn.own prototypeKey | none
  match proto with
  | .object parent => do
    guard (ordinary h parent)
    return allocate h { prototype := some parent }
  | _ => return allocate h normalObject

def callNamed (h : Store) (x : String) : Option (Outcome State V) := do
  let (_,body) ← localFunction h x
  let (v,t) ← runBody h [] body
  return (.normal v,t)

def eval (h : Store) : Expr → Option (Outcome State V)
  | .scalar x => do return (.normal (.primitive (← x.eval)),h)
  | .instance id => construct h id
  | .call id => callNamed h id
  | .name id => do return (.normal (← lookup h id),h)
  | .iteratorSymbol => do
    guard h.extra.arrayValues.isSome
    return (.normal (.symbol 0),h)
  | .arrayValues => do
    let f ← h.extra.arrayValues
    let (.normal _,t) ← array h [] | none
    return (.normal (.object f),t)
  | .symbol => some (.normal (.symbol h.extra.symbols),
      { h with extra := { h.extra with symbols := h.extra.symbols+1 } })
  | .opaque => some (wrap h)
  | .boxed x => do boxedValue h (← x.eval)
  | .errorBox message => some (errorValue h message)
  | .array items => array h items
  | .actuals items => do actuals h (← items.mapM scalarValue)
  | .closure body => some (closure h body)
  | .literal => some (allocate h normalObject)
  | .field prior key v => do
    let before ← eval h prior
    before.bind fun obj t => do
      let rhs ← eval t v
      rhs.bind fun value u => extendLiteral u obj key value
  | .member obj key => do
    let base ← eval h obj
    base.bind fun target t => do
      let index ← eval t key
      index.bind fun k u => readValue u target k
  | .apply op obj key attrs => do
    let base ← eval h obj
    base.bind fun target t => do
      let index ← eval t key
      index.bind fun k u => do
        let desc ← eval u attrs
        desc.bind fun arg s => operation s target k arg op
  | .typeOf v => do
    let out ← eval h v
    out.bind fun x t =>
      some (.normal (.primitive (.text (Assignments.ascii (typeofValue t x)))),t)
  | .negative v => do
    let out ← eval h v
    return out.map fun x => boolean (!Objects.Properties.truthy x)
  | .logicalAnd left right => do
    let before ← eval h left
    before.bind fun x t =>
      if Objects.Properties.truthy x then eval t right else some (.normal x,t)
  | .equal negate x y => do
    let left ← eval h x
    left.bind fun a t => do
      let right ← eval t y
      return right.map fun b => boolean (strictEq a b != negate)

def assign (strict : Bool) (h : Store) (obj : V) (key : Key) (v : V) : Option (Outcome State V) := do
  let i ← receiver h obj
  let w ← writeMember h i key v
  return if strict then strictResult v w else w.map (fun _ => v)

def erase (strict : Bool) (h : Store) (obj : V) (key : Key) : Option (Outcome State V) := do
  let i ← receiver h obj
  guard (accessible h i key)
  let d ← Test262.Properties.delete h i key
  match d with
  | (.normal false,t) => return (if strict then .typeError else .normal (boolean false),t)
  | _ => return d.map boolean

def perform (strict : Bool) (h : Store) : Action → Option (Outcome State V)
  | .evaluate expr => eval h expr
  | .write base key rhs => do
    let target ← eval h base
    target.bind fun obj a => do
      let index ← eval a key
      index.bind fun k b => do
        let right ← eval b rhs
        right.bind fun x c => do
          -- PutValue converts the captured key after evaluating the RHS.
          let property ← propertyKey c k
          assign strict c obj property x
  | .delete base key => do
    let target ← eval h base
    target.bind fun obj a => do
      let index ← eval a key
      index.bind fun k b => do erase strict b obj (← propertyKey b k)

end JsProof.Test262.DescriptorScripts
