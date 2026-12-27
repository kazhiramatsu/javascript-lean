import Test262ModuleNamesSyntax

/-!
Convert property keys before looking up a live export.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNames
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

open ModuleNamespace (units)

-- The numeric token denotes a nonnegative safe integer. ToPropertyKey
-- uses its canonical decimal form. A quoted spelling keeps leading zeros.
def staticKey : Reader String
  | ⟨.str v,_⟩ :: ts => do return (← key v,ts)
  | ⟨.number n,_⟩ :: ts => do
    guard (n ≤ 9007199254740991)
    return (← key (units (toString n)),ts)
  | _ => none

def field : Reader String
  | ⟨.dot,_⟩ :: ⟨.word label,_⟩ :: ts => do return (← key (units label),ts)
  | ⟨.lb,_⟩ :: ts => do
    let (name,⟨.rb,_⟩ :: rest) ← staticKey ts | none
    return (name,rest)
  | _ => none

def member (op : Access) (ts : Tokens) : Option (Term × Tokens) := do
  let (name,more) ← binding ts
  let (k,rest) ← field more
  if let some (inner,tail) := field rest then
    return (.property name (some k) inner op,tail)
  return (.property name none k op,rest)

def reflected : Reader Term
  | ⟨.word "Reflect",_⟩ :: ⟨.dot,_⟩ :: ⟨.word name,_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (x,⟨.comma,_⟩ :: more) ← binding ts | none
    let (k,rest) ← staticKey more
    if name == "set" then
      let ⟨.comma,_⟩ :: after := rest | none
      let (d,⟨.rp,_⟩ :: tail) ← literal after | none
      return (.property x none k (.put false d),tail)
    let ⟨.rp,_⟩ :: after := rest | none
    let op ← match name with
      | "has" => some Access.has
      | "get" => some .get
      | "deleteProperty" => some (.erase false)
      | _ => none
    return (.property x none k op,after)
  | _ => none

def globalName : Reader String
  | ⟨.word "globalThis",_⟩ :: ⟨.dot,_⟩ :: ⟨.word x,_⟩ :: ts => do
    guard (Realm.scriptIdentifier x)
    return (x,ts)
  | _ => none

def basic (ts : Tokens) : Option (Term × Tokens) := do
  if let some (k,⟨.word "in",_⟩ :: more) := staticKey ts then
    let (x,tail) ← binding more
    return (.property x none k .has,tail)
  if let some (k,more) := globalName ts then return (.global k,more)
  if let some pair := reflected ts then return pair
  if let some (d,more) := literal ts then return (.literal d,more)
  if let some pair := member .get ts then return pair
  let (x,more) ← binding ts
  return (.localName x,more)

def term : Reader Term
  | ⟨.word "typeof",_⟩ :: ts => do
    let (t,tail) ← basic ts
    -- typeof binds more tightly than the in operator.
    match t with
    | .property _ _ _ .get | .localName _ | .global _ | .literal _ => return (.typeOf t,tail)
    | _ => none
  | ⟨.word "delete",_⟩ :: ts => member (.erase true) ts
  | ts => basic ts

def writeMember (ts : Tokens) : Option (Term × Tokens) := do
  let (.property base via k _,⟨.eq,_⟩ :: rhs) ← member .get ts | none
  let (v,tail) ← literal rhs
  return (.property base via k (.put true v),tail)

end Parse

end JsProof.Test262.ModuleNames
