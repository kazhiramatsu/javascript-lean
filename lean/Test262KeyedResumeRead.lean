import Test262KeyedResumeSlots
import Test262KeyedScan

/-!
Direct calls, borrowed calls, and expected TypeErrors share a reader.
Unrelated side effects in arguments, catch bodies, dynamic property
lookups or helper assertions are rejected before execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedIterator (Iterator State View iterProto nextId method defaultView canonicalView)
open KeyedTable (Brand verifyRead verify_iff bound bound_iff)
open ObjectBox (World)
open Keyed (Cursor Scan)
open Generator (Phase Located Valid)
open KeyedTable.Read (take datum word kind Reader label)
open KeyedTable (Leaf Binding)
open KeyedIterator (Field)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

inductive Receiver where
  | implicitThis
  | same
  | value (leaf : Leaf)
  | other (view : Option View)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | discard
  | typeError
  | save
  deriving Repr, Lean.ToExpr

inductive Action where
  | regular (command : KeyedIterator.Command)
  | create (declare : Bool) (view : Option View)
  | call (receiver : Receiver) (expect : Expect)
  deriving Repr, Lean.ToExpr

structure Program where
  name : String
  kind : Brand
  items : KeyedTable.Initial
  body : List Action
  deriving Repr, Lean.ToExpr

def Action.observes : Action → Bool
  | .regular (.compare ..) | .call _ .typeError => true
  | _ => false

namespace Read

def factory : Reader (Option View) := fun t => do
  if let some u := take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp] t then
    return (none,u)
  let (v,t) ← KeyedIterator.Read.view (← take [.dot] t)
  return (some v,← take [.lp,.rp] t)

def collection : Reader Brand := fun t => do
  let (b,t) ← kind t
  guard (!b.weak)
  return (b,t)

def receiver (x : String) : Reader Receiver := fun t => do
  if let some u := take [.word "iterator"] t then return (.same,u)
  if let some u := take [.word x] t then
    if let some (v,z) := factory u then return (.other v,z)
    return (.value (.localVar x),u)
  if let some u := take [.lc,.rc] t then return (.value .blank,u)
  if let some u := take [.word "Symbol",.lp,.rp] t then return (.value (.symbol none),u)
  let (d,t) ← datum t
  return (.value (.literal d),t)

def invocation (x : String) : Reader Receiver := fun t => do
  let t ← take [.word "iterator",.dot,.word "next"] t
  if let some u := take [.lp,.rp] t then return (.implicitThis,u)
  let (r,t) ← receiver x (← take [.dot,.word "call",.lp] t)
  return (r,← take [.rp] t)

def assertion (x : String) : Reader Action := fun t => do
  let t ← take [.word "assert",.dot] t
  if let some u := take [.word "sameValue",.lp,.word "result"] t then
    let (f,t) ← KeyedIterator.Read.field u
    let (d,t) ← datum (← take [.comma] t)
    return (.regular (.compare "result" f (.literal d)),← label t)
  let t ← take [.word "throws",.lp,.word "TypeError",.comma,.word "function",.lp,.rp,.lc] t
  let (r,t) ← invocation x t
  return (.call r .typeError,← label (← take [.semi,.rc] t))

def create (x : String) : Reader Action := fun t => do
  let d := take [.word "var"] t
  let t ← take [.word "iterator",.eq,.word x] (d.getD t)
  let (v,t) ← factory t
  return (.create d.isSome v,t)

def modify (x : String) (b : Brand) : Reader Action := fun t => do
  let m := KeyedTable.adder b
  let t ← take [.word x,.dot,.word m.label,.lp] t
  let (a,t) ← datum t
  let (args,t) ← if b.paired then do
      let (y,t) ← datum (← take [.comma] t)
      pure ([Leaf.literal a,.literal y],t)
    else pure ([Leaf.literal a],t)
  let cmd := KeyedTable.Command.run ⟨.leaf (.localVar x),[⟨m,none,args⟩]⟩
  return (.regular (.regular cmd),← take [.rp] t)

def action (x : String) (b : Brand) : Reader Action := fun t => do
  if let some rest := take [.word "var",.word "result"] t then
    return (.regular (.declare "result"),rest)
  if let some rest := take [.word "result",.eq] t then
    let (r,t) ← invocation x rest
    return (.call r .save,t)
  if let some (r,t) := invocation x t then return (.call r .discard,t)
  assertion x t <|> create x t <|> modify x b t

def commands (x : String) (b : Brand) : Nat → Tokens → Option (List Action)
  | _, [] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (a,t) ← action x b t
    return a :: (← commands x b fuel (← take [.semi] t))

def plain : KeyedTable.Item → Bool
  | .atom (.literal _) | .array [.literal _,.literal _] => true
  | _ => false

def supported : KeyedTable.Initial → Bool
  | .omit | .nullish _ => true
  | .array xs => xs.all plain

end Read

def parse (t : Tokens) : Option Program := do
  let (x,t) ← word (← take [.word "var"] t)
  guard (x == "map" || x == "set")
  let (b,t) ← Read.collection (← take [.eq,.word "new"] t)
  let (items,t) ← KeyedTable.Read.initial t
  guard (Read.supported items)
  let body ← Read.commands x b 96 (← take [.semi] t)
  guard (body.any Action.observes)
  return ⟨x,b,items,body⟩
end JsProof.Test262.KeyedResume
