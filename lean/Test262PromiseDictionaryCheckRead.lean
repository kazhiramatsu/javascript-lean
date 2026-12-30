import Test262PromiseDictionarySyntax
import Test262GeneratorMetaRealm

/-!
Synchronous callbacks and native reactions use the same result observation language. Keep string indices, symbol identity, saved key arrays, prototypes and actual property values separate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionary.Check
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Expected where
  | scalar (d : Datum)
  | localName (name : String)
  | prototype
  deriving Repr, Lean.ToExpr

inductive Access where
  | parent (field : Option Key)
  | property (field : Key) (sub : Option Key)
  | own (field : Key)
  | keyAt (i : Nat)
  | length (saved : Bool)
  deriving Repr, Lean.ToExpr

inductive Test where
  | save
  | same (access : Access) (expected : Expected)
  | order (enumerableStrings : Bool) (expected : List Text)
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take message)
open GeneratorMeta (ascii)

def symbol : Tokens → Option (Key × Tokens)
  | ⟨.word "sym",_⟩::xs => some (.symbol 0,xs)
  | ⟨.word "hiddenSym",_⟩::xs => some (.symbol 1,xs)
  | _ => none

def field : Tokens → Option (Key × Tokens)
  | ⟨.str t,_⟩::xs => some (.string t,xs)
  | ts => symbol ts

def member : Tokens → Option (Key × Tokens)
  | ⟨.dot,_⟩::⟨.word x,_⟩::t => some (key x,t)
  | ⟨.lb,_⟩::t => do
    let (k,t) ← field t
    return (k,← take [.rb] t)
  | _ => none

def expected : Tokens → Option (Expected × Tokens)
  | ⟨.word "Object",_⟩::⟨.dot,_⟩::⟨.word "prototype",_⟩::t => some (.prototype,t)
  | ts => do
    if let some (.literal d,t) := PromiseMethod.literal ts then return (.scalar d,t)
    let ⟨.word name,_⟩::t := ts | none
    guard (["obj","obj1","obj2","error","sym","hiddenSym","fulfilledEntry",
      "rejectedEntry"].contains name)
    return (.localName name,t)

def reflect (name : String) :=
  take [.word "Reflect",.dot,.word "ownKeys",.lp,.word name,.rp]

def access (name : String) (ts : Tokens) : Option (Access × Tokens) := do
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word name] ts then
    if let some (k,t) := member t then return (.parent (some k),← take [.rp] t)
    return (.parent none,← take [.rp] t)
  if let some t := take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
      .dot,.word "call",.lp,.word name,.comma] ts then
    let (k,t) ← field t
    return (.own k,← take [.rp] t)
  if let some t := take [.word "keys",.dot,.word "length"] ts then return (.length true,t)
  if let some (⟨.number i,_⟩::⟨.rb,_⟩::t) := take [.word "keys",.lb] ts then
    return (.keyAt i,t)
  if let some t := reflect name ts then return (.length false,← take [.dot,.word "length"] t)
  let (k,t) ← member (← take [.word name] ts)
  if let some (q,t) := member t then
    guard ([key "status",key "value",key "reason"].contains q)
    return (.property k (some q),t)
  return (.property k none,t)

def names : Nat → Tokens → Option (List Text × Tokens)
  | _,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,⟨.str v,_⟩::ts => do
    if let some ts := take [.rb] ts then return ([v],ts)
    let (tail,ts) ← names n (← take [.comma] ts)
    return (v::tail,ts)
  | _,_ => none

def observation (name : String) (ts : Tokens) : Option (Test × Tokens) := do
  if let some ts := take [.word "var",.word "keys",.eq] ts then
    return (.save,← take [.semi] (← reflect name ts))
  if let some ts := take [.word "assert",.dot,.word "compareArray",.lp] ts then
    let keys := take [.word "Object",.dot,.word "keys",.lp,.word name,.rp] ts
    let t ← keys <|> reflect name ts
    let (xs,t) ← names 8 (← take [.comma,.lb] t)
    return (.order keys.isSome xs,← message t)
  let (op,t) ← access name (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (value,t) ← expected (← take [.comma] t)
  return (.same op value,← message t)

def checks (name : String) : Nat → Tokens → Option (List Test × Tokens)
  | 0,_ => none
  | n+1,ts => do
    match observation name ts with
    | none => return ([],ts)
    | some (x,t) =>
      let (rest,t) ← checks name n t
      return (x::rest,t)

end Read

end JsProof.Test262.PromiseDictionary.Check
