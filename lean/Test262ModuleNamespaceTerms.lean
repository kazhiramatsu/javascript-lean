import Test262ModuleNamespaceScan

/-!
Parse exact property keys and argument lists for supported built-ins.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

def quotedKey (text : Text) : Option String := do
  guard (text.all fun u => u < 128 || (0x3b1 ≤ u && u ≤ 0x3c9))
  return String.ofList (text.map Char.ofNat)

def freshSymbol : Reader Key
  | ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: rest
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest => some (.fresh,rest)
  | _ => none

def key : Reader KeyExpr
  | ⟨.word "Symbol",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "toStringTag",_⟩ :: rest =>
    some (.constant .tag,rest)
  | ⟨.word "Symbol",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "iterator",_⟩ :: rest =>
    some (.constant .iterator,rest)
  | ⟨.word "Symbol",_⟩ :: ts => do
    let (k,rest) ← freshSymbol ts
    return (.constant k,rest)
  | ⟨.str text,_⟩ :: rest => do return (.constant (.name (← quotedKey text)),rest)
  | ⟨.number n,_⟩ :: rest => do
    guard (n ≤ 9007199254740991)
    return (.constant (.name (toString n)),rest)
  | ts => do
    let (x,rest) ← binding ts
    return (.variable x,rest)

def path (ts : Tokens) : Option (Path × Tokens) := do
  let (x,rest) ← binding ts
  if let ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: tail := rest then return (⟨x,some k⟩,tail)
  return (⟨x,none⟩,rest)

def field : Reader KeyExpr
  | ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: rest => some (.constant (.name k),rest)
  | ⟨.lb,_⟩ :: ts => do
    let (k,⟨.rb,_⟩ :: rest) ← key ts | none
    return (k,rest)
  | _ => none

def flags (c : Change) (x : String) (b : Bool) : Option Change := do
  match x with
  | "enumerable" =>
    guard c.enumerable.isNone
    return {c with enumerable := some b}
  | "writable" =>
    guard c.writable.isNone
    return {c with writable := some b}
  | "configurable" =>
    guard c.configurable.isNone
    return {c with configurable := some b}
  | _ => none

def change : Nat → Change → Reader Change
  | _,c,⟨.rc,_⟩ :: tail => some (c,tail)
  | n+1,c,⟨.word x,_⟩ :: ⟨.colon,_⟩ :: ts => do
    let (d,rest) ← literal ts
    let next ← if x == "value" then do
        guard c.value.isNone
        pure {c with value := some (.scalar d)}
      else do
        let .flag b := d | none
        flags c x b
    match rest with
    | ⟨.rc,_⟩ :: tail => return (next,tail)
    | ⟨.comma,_⟩ :: tail => change n next tail
    | _ => none
  | _,_,_ => none

def args (op : Access) (ts : Tokens) : Option (Term × Tokens) := do
  let (p,⟨.comma,_⟩ :: rest) ← path ts | none
  let (k,⟨.rp,_⟩ :: tail) ← key rest | none
  return (.apply op p k,tail)

def define (throwing : Bool) (ts : Tokens) : Option (Term × Tokens) := do
  let (p,⟨.comma,_⟩ :: rest) ← path ts | none
  let (k,⟨.comma,_⟩ :: ⟨.lc,_⟩ :: fields) ← key rest | none
  let (c,⟨.rp,_⟩ :: tail) ← change 4 {} fields | none
  return (.apply (.define throwing c) p k,tail)

def reflectSet (ts : Tokens) : Option (Term × Tokens) := do
  let (p,⟨.comma,_⟩ :: rest) ← path ts | none
  let (k,more) ← key rest
  match more with
  | ⟨.rp,_⟩ :: tail => return (.apply (.set false .undef) p k,tail)
  | ⟨.comma,_⟩ :: value =>
    let (d,⟨.rp,_⟩ :: tail) ← literal value | none
    return (.apply (.set false d) p k,tail)
  | _ => none

def setPrototype (reflect : Bool) (ts : Tokens) : Option (Term × Tokens) := do
  let (p,⟨.comma,_⟩ :: rest) ← path ts | none
  match rest with
  | ⟨.word "null",_⟩ :: ⟨.rp,_⟩ :: tail => return (.proto (.change reflect none) p,tail)
  | _ =>
    let (x,⟨.rp,_⟩ :: tail) ← binding rest | none
    return (.proto (.change reflect (some x)) p,tail)

def call (reflect : Bool) (method : String) (ts : Tokens) : Option (Term × Tokens) := do
  match method,reflect with
  | "deleteProperty",true => args (.delete false) ts
  | "set",true => reflectSet ts
  | "has",true => args .has ts
  | "hasOwn",false => args .own ts
  | "getOwnPropertyDescriptor",_ => args .descriptor ts
  | "defineProperty",_ => define (!reflect) ts
  | "setPrototypeOf",_ => setPrototype reflect ts
  | _,_ =>
    let (p,⟨.rp,_⟩ :: tail) ← path ts | none
    let t ← match method,reflect with
      | "getPrototypeOf",_ => some (Term.proto .get p)
      | "isExtensible",_ => some (.proto .extensible p)
      | "preventExtensions",_ => some (.proto (.prevent reflect) p)
      | "getOwnPropertyNames",false => some (.list .strings p)
      | "getOwnPropertySymbols",false => some (.list .symbols p)
      | "freeze",false => some (.freeze p)
      | "isFrozen",false => some (.frozen p false)
      | "keys",false => some (.list .enumerable p)
      | "ownKeys",true => some (.list .all p)
      | _,_ => none
    return (t,tail)

end Parse

end JsProof.Test262.ModuleNamespace
