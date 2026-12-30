import Test262PromiseDictionaryCheckRead
import Test262PromiseDictionaryRejection

/-!
Record expressions support immediate fulfillment or rejection, a fixed local object and a saved error reference. Preserve descriptor attributes and assignment mode. Ordinary literals exclude __proto__, non-literal fields and keys capable of triggering thenable assimilation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryRecords
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

structure Promise where
  reject : Bool
  arg : PromiseDictionary.Check.Expected
  deriving Repr, Lean.ToExpr

inductive Field where
  | data (name : Key) (value : Promise)
  | define (name : Key) (value : Promise) (enumerable configurable : Bool)
  | assign (name : Key) (value : Promise)
  | poison (name : Key) (enumerable : Bool)
  deriving Repr, Lean.ToExpr

inductive Origin where
  | literal
  | bare
  | inherited (p : Promise)
  | function
  | proxy
  deriving Repr, Lean.ToExpr

inductive Locals where
  | empty
  | object
  | pair
  | symbols
  | saved
  deriving Repr, Lean.ToExpr

structure Source where
  locals : Locals
  origin : Origin
  fields : List Field
  deriving Repr, Lean.ToExpr

structure Program where
  op : Variant
  source : Source
  tests : List PromiseDictionary.Check.Test
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take sameLine)
open PromiseDictionary.Check.Read (expected field)

def bool : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def immediate (ts : Tokens) : Option (Promise × Tokens) := do
  let ⟨.word method,_⟩::⟨.lp,_⟩::t ← take [.word "Promise",.dot] ts | none
  guard (method = "resolve" ∨ method = "reject")
  let (arg,t) ← expected t
  match arg with
  | .prototype => none
  | _ => return (⟨method == "reject",arg⟩,← take [.rp] t)

def fieldName (x : String) := ["key","first","second","third","fourth","fifth","sixth",
  "fulfilled","rejected","str","visible","hidden","a","b","c"].contains x

def entries : Nat → Tokens → Option (List Field × Tokens)
  | _,⟨.rc,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let ⟨.word name,_⟩::⟨.colon,_⟩::t := ts | none
    guard (fieldName name)
    let (v,t) ← immediate t
    let item := Field.data (key name) v
    if let some t := take [.rc] t then return ([item],t)
    let (rest,t) ← entries n (← take [.comma] t)
    return (item::rest,t)

def literal (ts : Tokens) := do entries 8 (← take [.lc] ts)

def getter (k : Key) (enumerable : Bool) (ts : Tokens) : Option (Field × Tokens) := do
  let t ← take [.word "configurable",.colon,.word "true",.comma,.word "get",.colon,
    .word "function",.lp,.rp,.lc,.word "throw"] ts
  guard (sameLine t)
  let ⟨.str _,_⟩::t ← take [.word "new",.word "Test262Error",.lp] t | none
  return (.poison k enumerable,← take [.rp,.semi,.rc,.rc,.rp,.semi] t)

def descriptor (ts : Tokens) : Option (Field × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "input",.comma] ts
  let (k,t) ← field t
  let t ← take [.comma,.lc] t
  if let some t := take [.word "value",.colon] t then
    let (p,t) ← immediate t
    let (e,t) ← bool (← take [.comma,.word "enumerable",.colon] t)
    let (c,t) ← bool (← take [.comma,.word "configurable",.colon] t)
    return (.define k p e c,← take [.rc,.rp,.semi] t)
  let (e,t) ← bool (← take [.word "enumerable",.colon] t)
  let t ← take [.comma] t
  if let some t := take [.word "value",.colon] t then
    let (p,t) ← immediate t
    return (.define k p e false,← take [.rc,.rp,.semi] t)
  getter k e t

def extras : Nat → Tokens → Option (List Field × Tokens)
  | 0,_ => none
  | n+1,t => do
    match descriptor t with
    | some (x,t) =>
      let (rest,t) ← extras n t
      return (x::rest,t)
    | none => return ([],t)

def decl (name : String) := take [.word "var",.word name,.eq,.lc,.rc,.semi]

def symbols (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.str _,_⟩::t ← take [.word "var",.word name,.eq,.word "Symbol",.lp] ts | none
  take [.rp,.semi] t

def locals (t : Tokens) : Option (Locals × Tokens) := do
  if let some t := decl "obj" t then return (.object,t)
  if let some t := decl "obj1" t then return (.pair,← decl "obj2" t)
  if let some t := symbols "sym" t then return (.symbols,← symbols "hiddenSym" t)
  if let some t := PromiseDictionary.Read.declareError t then return (.saved,t)
  return (.empty,t)

end Read
end JsProof.Test262.PromiseDictionaryRecords
