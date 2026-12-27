import ObjectKeyedGate
import Test262GeneratorMetaLex
import Test262Source

/-!
An empty constructor invocation yields a fresh, branded collection.
Object and array literals, prototypes, symbols and primitives do not
carry collection data. Function expressions are empty and can only be
passed as arguments. The only permitted aliases are declared instances
and the result of retrieving an intrinsic size descriptor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedBrand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Method Slots slot enter)
open GeneratorMeta (Reader)

abbrev Brand := Keyed.Kind
abbrev Tokens := GeneratorMeta.Tokens
abbrev lexAll := GeneratorMeta.lexAll

structure Declaration where
  name : String
  kind : Brand
  deriving Repr, Lean.ToExpr

inductive Source where
  | proto (kind : Brand) (method : Method)
  | inherited (name : String) (method : Method)
  | getter
  deriving Repr, Lean.ToExpr

inductive Item where
  | literal (v : Datum)
  | symbol
  | array
  | ordinary
  | callback
  | proto (kind : Brand)
  | fresh (kind : Brand)
  deriving Repr, Lean.ToExpr

def Item.brand : Item → Option Brand
  | .fresh k => some k
  | _ => none

structure Claim where
  localVar : Option Declaration
  source : Source
  receiver : Item
  args : List Item
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (item : Declaration)
  | descriptor (kind : Brand)
  | control (name : String)
  | rejected (c : Claim)
  deriving Repr, Lean.ToExpr

def Command.asserts : Command → Bool
  | .rejected _ => true
  | _ => false

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open GeneratorMeta.Read (take word datum)

def validName (x : String) : Bool :=
  ["s","m","set","map","ws","wm","weakmap","weakMap","weakset","weakSet"].contains x

def name : Reader String := fun t => do
  let (x,t) ← word t
  guard (validName x)
  return (x,t)

def kind : Reader Brand
  | ⟨.word "Map",_⟩::t => some (.map,t)
  | ⟨.word "Set",_⟩::t => some (.set,t)
  | ⟨.word "WeakMap",_⟩::t => some (.weakMap,t)
  | ⟨.word "WeakSet",_⟩::t => some (.weakSet,t)
  | _ => none

def fresh : Reader Brand := fun t => do
  let (k,t) ← kind (← take [.word "new"] t)
  return (k,← take [.lp,.rp] t)

def prototype : Reader Brand := fun t => do
  let (k,t) ← kind t
  return (k,← take [.dot,.word "prototype"] t)

def member : Reader Method := fun t => do
  let (x,t) ← word (← take [.dot] t)
  let m ← Method.fromName x
  guard (decide (m ≠ .size))
  return (m,t)

def declaration : Reader Declaration := fun t => do
  let (x,t) ← name (← take [.word "var"] t)
  let (k,t) ← fresh (← take [.eq] t)
  return (⟨x,k⟩,← take [.semi] t)

def source : Reader Source := fun t => do
  if let some t := take [.word "descriptor",.dot,.word "get"] t then return (.getter,t)
  if let some (k,t) := prototype t then
    let (m,t) ← member t
    return (.proto k m,t)
  let (x,t) ← name t
  let (m,t) ← member t
  return (.inherited x m,t)

def item : Reader Item := fun t => do
  if let some (k,t) := fresh t then return (.fresh k,t)
  if let some (k,t) := prototype t then return (.proto k,t)
  if let some t := take [.lb,.rb] t then return (.array,t)
  if let some t := take [.lc,.rc] t then return (.ordinary,t)
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] t then return (.callback,t)
  let (v,t) ← datum t
  return (.literal v,t)

def arguments : Nat → Reader (List Item)
  | 0,t => do return ([],← take [.rp] t)
  | fuel+1,t => do
    if let some t := take [.rp] t then return ([],t)
    let (x,t) ← item (← take [.comma] t)
    let (rest,t) ← arguments fuel t
    return (x::rest,t)

def rejected : Reader Command := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] t
  let dec := declaration t
  let (fn,t) ← source ((dec.map Prod.snd).getD t)
  let (self,t) ← item (← take [.dot,.word "call",.lp] t)
  let (args,t) ← arguments 4 t
  let t ← take [.semi,.rc] t
  return (.rejected ⟨dec.map Prod.fst,fn,self,args⟩,
    ← take [.semi] (← GeneratorMeta.Read.label t))

def command : Reader Command := fun t => do
  if let some (d,t) := declaration t then return (.declare d,t)
  if let some t := take [.word "var",.word "descriptor",.eq,.word "Object",.dot,
      .word "getOwnPropertyDescriptor",.lp] t then
    let (k,t) ← prototype t
    let t ← take [.comma,.str (GeneratorMeta.ascii "size"),.rp,.semi] t
    return (.descriptor k,t)
  if let some t := take [.word "descriptor",.dot,.word "get",.dot,.word "call",.lp] t then
    let (x,t) ← name t
    return (.control x,← take [.rp,.semi] t)
  rejected t

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← command t
    return x::(← commands n t)

end Read

def parse (t : Tokens) : Option Program := do
  let body ← Read.commands 24 t
  guard (body.any Command.asserts)
  return ⟨body⟩
end JsProof.Test262.KeyedBrand
