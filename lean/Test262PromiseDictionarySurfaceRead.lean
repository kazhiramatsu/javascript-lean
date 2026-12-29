import Test262PromiseDictionarySyntax
import Test262PromiseSurfaceReadProperty

/-!
Read the owner key, optional function-valued expectation, length or name descriptor, and constructor checks independently. Only a reference to the same standard member is allowed as a function-valued expectation. The arrow token cannot start on a new line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionarySurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open PromiseSurface (Spec)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

inductive Kind where
  | standard | property | direct | construct
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Query where
  | owner (spec : Spec)
  | metadata (isLength : Bool) (spec : Spec)
  | extensible
  | parent
  | construct (expected : Bool)
  deriving Repr, Lean.ToExpr

inductive Program where
  | attempt (spec : Spec)
  | keyed (v : Variant) (q : Query)
  deriving Repr, Lean.ToExpr

def Program.kind : Program → Kind
  | .attempt _ => .standard
  | .keyed _ (.owner _) | .keyed _ (.metadata ..) => .property
  | .keyed _ (.construct _) => .construct
  | _ => .direct

def Program.label : Program → String
  | .attempt _ => "try"
  | .keyed v _ => v.label

namespace Read
open GeneratorMeta (ascii)
open PromiseMethod (take sameLine message)
open PromiseDictionary.Read (member)
open PromiseSurface.Read (spec terminator bool)

def endProbe (ts : Tokens) : Option Unit := do
  let [] ← terminator (← take [.rp] ts) | none

def standard (t : Tokens) : Option Program := do
  let t ← take [.comma,.str (ascii "try"),.comma,.lc,.word "value",.colon,
    .word "Promise",.dot,.word "try",.comma] t
  let (d,t) ← ProxyOrigin.Read.fields 4 {} t
  let some w := d.writable | none
  let some e := d.enumerable | none
  let some c := d.configurable | none
  guard d.value.isNone
  endProbe t
  return .attempt ⟨none,w,e,c⟩

def owner (t : Tokens) : Option Program := do
  let ⟨.str key,_⟩ :: t ← take [.comma] t | none
  let v ← if key == ascii "allKeyed" then some Variant.all else
    if key == ascii "allSettledKeyed" then some .settled else none
  let (d,t) ← spec (← take [.comma] t)
  endProbe t
  return .keyed v (.owner d)

def descriptor (t : Tokens) : Option Program := do
  let t ← take [.word "verifyProperty",.lp,.word "Promise"] t
  if let some piece := take [.dot] t then
    let (v,t) ← PromiseDictionary.Read.name piece
    let ⟨.str k,_⟩ :: t ← take [.comma] t | none
    guard (k == ascii "length" || k == ascii "name")
    let (d,t) ← spec (← take [.comma] t)
    endProbe t
    return .keyed v (.metadata (k == ascii "length") d)
  standard t <|> owner t

def simple (t : Tokens) : Option Program := do
  let t ← take [.word "assert"] t
  if let some u := take [.lp,.word "Object",.dot,.word "isExtensible",.lp] t then
    let (v,t) ← member u
    let [] ← message (← take [.rp] t) | none
    return .keyed v .extensible
  let t ← take [.dot,.word "sameValue",.lp] t
  if let some u := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (v,t) ← member u
    let [] ← message (← take [.rp,.comma,.word "Function",.dot,.word "prototype"] t) | none
    return .keyed v .parent
  let (v,t) ← member (← take [.word "isConstructor",.lp] t)
  let (expected,t) ← bool (← take [.rp,.comma] t)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp]
    (← message t)
  guard (sameLine t)
  let (w,t) ← member (← take [.arrow,.lc,.word "new"] t)
  guard (v = w)
  let [] ← take [.lp,.lc,.rc,.rp,.semi,.rc,.rp,.semi] t | none
  return .keyed v (.construct expected)

end Read

def parse (t : Tokens) := Read.descriptor t <|> Read.simple t
end JsProof.Test262.PromiseDictionarySurface
