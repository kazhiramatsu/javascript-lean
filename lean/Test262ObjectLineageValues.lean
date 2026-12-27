import Test262ObjectLineageRealm
import ObjectKeys

/-!
Evaluate source atoms and member paths left to right. Accesses go through
the heap's ordinary descriptor search. Calls to the fixed method are
checked by their inherited identity before any argument evaluation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)

def allocate (h : World) (o : Object) : V × World :=
  let (i,t) := h.allocate o
  (.object i,t)

def makeAtom (h : World) : Atom → Option (V × World)
  | .primitive v => some (v,h)
  | .symbol _ =>
    some (.symbol h.extra.symbols,{h with extra := {h.extra with symbols := h.extra.symbols+1}})
  | .reference x => do return (← lookup h x,h)
  | .intrinsic x => do return (.object (← builtin x),h)
  | .scriptThis => some (.object globalId,h)
  | .literal fields =>
    let base : Object := {prototype := objectParent}
    some (allocate h (fields.foldl (fun o e => o.put e.1 (.fresh e.2)) base))
  | .array items => do
    let o ← Arrays.literal (some Brand.array.prototype) (items.map some)
    return allocate h o
  | .function kind => some (generated h kind)

def fields (h : World) : V → List Key → Option V
  | v,[] => some v
  | .object i,k::ks => do fields h (← read h i k) ks
  | _,_ => none

def operand (h : World) (v : Operand) : Option (V × World) := do
  let (x,t) ← makeAtom h v.atom
  return (← fields t x v.path,t)

def arguments (h : World) : List Operand → Option (List V × World)
  | [] => some ([],h)
  | v::vs => do
    let (x,t) ← operand h v
    let (xs,u) ← arguments t vs
    return (x::xs,u)

def typeof (h : World) : V → V
  | .object i => str (if callable h i then "function" else "object")
  | v => ObjectBox.typeof ObjectBox.initial v

def namedReader (h : World) (i : ObjectId) : Option V := do
  let .object id ← read h i (key "valueOf") | none
  match ← method h id with
  | .captured v => return v
  | .reader field => read h i (key field)

def isSymbol : Key → Bool
  | .symbol _ => true
  | .string _ => false

def inspect (h : World) (view : View) (v : V) : Option V := do
  if let .typeOf := view then return typeof h v
  let .object i := v | none
  let o ← h.node i
  match view with
  | .valueOf => namedReader h i
  | .namesLength symbols =>
    guard (h.extra.created.contains i)
    return num (o.ownKeys.filter fun k => isSymbol k == symbols).length
  | .extensible => return flag o.extensible
  | .ownPrototype =>
    guard (i == isPrototypeId)
    return flag (o.own (key "prototype")).isSome
  | .stringTag =>
    guard (i == isPrototypeId && callable h i)
    return str "[object Function]"
  | .typeOf => none

def query (h : World) (reflect : Bool) (v : V) : ResultOf := do
  let operation := if reflect then Lineage.reflectGet h v else Lineage.objectGet realm h v
  let (result,t) ← operation
  return (result,record t (.get reflect v result))

def available (h : World) (v : V) : Bool :=
  match v with
  | .object i => decide (read h i (key "isPrototypeOf") = some (.object isPrototypeId))
  | _ => false

def membership (h : World) (receiver v : V) : ResultOf := do
  let (result,t) ← Lineage.isPrototypeOf realm h receiver v
  return (result.map flag,record t (.membership receiver v result))

def instanceOf (h : World) (v target : V) : ResultOf := do
  let .object id := target | return (.typeError,h)
  if !callable h id then return (.typeError,h)
  let .object i := v | return (.normal (flag false),h)
  let .object proto ← read h id (key "prototype") | return (.typeError,h)
  return (.normal (flag (← Lineage.contains h i proto)),h)
end JsProof.Test262.ObjectLineage
