import Test262ObjectBoxNumbers
import Test262ObjectBoxRealm

/-!
Wrapper methods and narrow coercions. Inherited reads stay inside the
prototype graph. Implicit equality is supported for the same primitive
kind and its own wrapper. No user-defined conversion is attempted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def typeof (h : World) : V → V
  | .primitive .undef => str "undefined"
  | .primitive .null => str "object"
  | .primitive (.number _) => str "number"
  | .primitive (.flag _) => str "boolean"
  | .primitive (.text _) => str "string"
  | .primitive (.big _) => str "bigint"
  | .symbol _ => str "symbol"
  | .object i => str (if callable h i then "function" else "object")

def truth : V → Bool
  | .primitive d => d.truth
  | _ => true

def strict : V → V → Bool
  | .primitive (.number a),.primitive (.number b) => a.strictEqual b
  | a,b => decide (a = b)

def primitiveEqual (x y : V) : Option Bool := do
  guard (decide (wrapperType x = wrapperType y))
  return strict x y

def loose (h : World) (x y : V) : Option Bool :=
  match x,y with
  | .primitive .null,.primitive .undef | .primitive .undef,.primitive .null => some true
  | .object i,.object j => some (i == j)
  | .object _,.primitive .null | .object _,.primitive .undef
  | .primitive .null,.object _ | .primitive .undef,.object _ => some false
  | .object i,v | v,.object i => do primitiveEqual (← wrapped h i) v
  | a,b => primitiveEqual a b

def text : V → Option Text
  | .primitive (.text s) => some s
  | .primitive (.number n) => NumberText.render n
  | .primitive (.flag b) => some (GeneratorMeta.ascii (if b then "true" else "false"))
  | .primitive .null => some (GeneratorMeta.ascii "null")
  | .primitive .undef => some (GeneratorMeta.ascii "undefined")
  | _ => none

def plus (a b : V) : Option V := do
  match a,b with
  | .primitive (.number x),.primitive (.number y) => return .primitive (.number (← numeric false x y))
  | .primitive (.big x),.primitive (.big y) => return .primitive (.big (x+y))
  | .primitive (.text _),_ | _,.primitive (.text _) =>
    return .primitive (.text ((← text a) ++ (← text b)))
  | _,_ => none

def times : V → V → Option V
  | .primitive (.number a),.primitive (.number b) => do return .primitive (.number (← numeric true a b))
  | .primitive (.big a),.primitive (.big b) => some (.primitive (.big (a*b)))
  | _,_ => none

def read (h : World) (i : ObjectId) (k : Key) : Option V := do
  match ← Objects.search h i k h.nodes.length with
  | none => return .undef
  | some ⟨_,.data v ..⟩ => return v
  | _ => none

def own (h : World) (i : ObjectId) (k : Key) : Option V := do
  let .data v .. ← (← h.node i).own k | none
  return v

def chain (h : World) (want : ObjectId) : Nat → ObjectId → Option Bool
  | 0,_ => none
  | fuel+1,i => do
    match (← h.node i).prototype with
    | none => return false
    | some parent => if parent == want then return true else chain h want fuel parent

def inherits (h : World) (brand : Brand) : V → Option Bool
  | .object id => chain h brand.prototype h.nodes.length id
  | _ => some false

def internal (h : World) (id : ObjectId) : Option V :=
  if id == Brand.boolean.prototype then some (flag false)
  else if id == Brand.number.prototype then some (num 0)
  else if id == Brand.string.prototype then some (str "")
  else wrapped h id

def valueOf (h : World) (v : V) : Option (V × World) := do
  if let .object i := v then
    let .object method ← read h i (key "valueOf") | none
    if method == Brand.ordinary.method then return ← applyObject h .valueOf v
    let original ← internal h i
    let brand ← wrapperType original
    guard (method == brand.method)
    return (original,h)
  guard (wrapperType v).isSome
  return (v,h)

def display (h : World) (localize : Bool) (v : V) : Option V := do
  if let .object i := v then
    let o ← h.node i
    guard ((o.own (key "toString")).isNone)
    if localize then guard (o.own (key "toLocaleString")).isNone
    if let some inner := internal h i then
      guard (!localize)
      return .primitive (.text (← text inner))
    guard (!callable h i && !h.extra.arrays.contains i && i != Brand.array.prototype &&
      i != Brand.symbol.prototype && i != Brand.bigint.prototype)
    return str "[object Object]"
  guard (!localize && (wrapperType v).isSome)
  return .primitive (.text (← text v))

def methodFor (h : World) (v : V) (ctor : Bool) : Option V := do
  if let .object i := v then return ← read h i (key (if ctor then "constructor" else "valueOf"))
  let b ← wrapperType v
  return .object (if ctor then b.ctor else b.method)

def inspect (h : World) (op : View) (v : V) : Option V := do
  match op with
  | .typeOf => return typeof h v
  | .negate => return flag (!truth v)
  | .truth => return flag (truth v)
  | .stringify => return .primitive (.text (← text v))
  | .constructor => methodFor h v true
  | .method => methodFor h v false
  | .toString => display h false v
  | .toLocaleString => display h true v
  | .inherits b | .instanceOf b => return flag (← inherits h b v)
  | .valueOf => none
  | _ =>
    let .object i := v | none
    match op with
    | .prototype => read h i (key "prototype")
    | .lookup k => own h i k
    | .hasOwn k =>
      let o ← h.node i
      guard ((o.own (key "hasOwnProperty")).isNone)
      guard (decide (k = Assign.lengthKey ∨ k = key "prototype"))
      return flag (o.own k).isSome
    | .invoke => functionResult h i
    | _ => none
end JsProof.Test262.ObjectBox
