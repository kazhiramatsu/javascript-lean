import Test262KeyedTableSyntax

/-!
A bounded reader for normal data operations. Unknown tails, array
holes, spreads, property setters and chained construction with ambiguous
precedence are rejected. The limits apply only to source admission.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

namespace Read

def symbol : Reader Leaf := fun t => do
  let t ← take [.word "Symbol"] t
  if let some t := take [.lp,.rp] t then return (.symbol none,t)
  if let some t := take [.lp] t then
    let (s,t) ← text t
    return (.symbol (some s),← take [.rp] t)
  if let some t := take [.dot,.word "for",.lp] t then
    let (s,t) ← text t
    return (.intern s,← take [.rp] t)
  let (x,t) ← word (← take [.dot] t)
  return (.wellKnown (← Symbols.lookup x),t)

def object : Reader Leaf := fun t => do
  if let some t := take [.lc,.rc] t then return (.blank,t)
  if let some t := take [.lb,.rb] t then return (.emptyArray,t)
  let (s,t) ← text (← take [.lc] t)
  guard (decide (s ≠ GeneratorMeta.ascii "__proto__"))
  let (d,t) ← datum (← take [.colon] t)
  return (.field s d,← take [.rc] t)

def prototype : Reader Leaf := fun t => do
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (x,t) ← name t
    return (.protoOf x,← take [.rp] t)
  let (b,t) ← kind t
  return (.proto b,← take [.dot,.word "prototype"] t)

def leaf : Reader Leaf := fun t => do
  if let some (d,t) := datum t then return (.literal d,t)
  if let some (x,t) := name t then return (.localVar x,t)
  symbol t <|> object t <|> prototype t

def items (read : Reader α) (close : Atom) : Nat → Reader (List α)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [close] t then return ([],t)
    let (v,t) ← read t
    if let some t := take [close] t then return ([v],t)
    let (vs,t) ← items read close n (← take [.comma] t)
    return (v::vs,t)

def item : Reader Item := fun t => do
  if let some t := take [.lb] t then
    let (vs,t) ← items leaf .rb 16 t
    return (.array vs,t)
  let (x,t) ← leaf t
  return (.atom x,t)

def initial : Reader Initial := fun t => do
  if let some t := take [.lp,.rp] t then return (.omit,t)
  if let some t := take [.lp] t then
    if let some t := take [.lb] t then
      let (vs,t) ← items item .rb 64 t
      return (.array vs,← take [.rp] t)
    let (d,t) ← datum t
    guard (decide (d = .null ∨ d = .undef))
    return (.nullish d,← take [.rp] t)
  guard ((take [.dot] t).isNone)
  return (.omit,t)

def ctor : Reader Ctor := fun t => do
  if let some (b,t) := kind t then return (.direct b,t)
  let (x,t) ← className t
  return (.derived x,t)

def base : Reader Base := fun t => do
  if let some t := take [.word "new"] t then
    let (c,t) ← ctor t
    let (v,t) ← initial t
    return (.construct c v,t)
  let (v,t) ← leaf t
  return (.leaf v,t)

def method (x : String) : Option Method := do
  let m ← Method.fromName x
  guard ([Method.add,.set,.get,.has,.delete,.clear,.size].contains m)
  return m

def call : Reader Call := fun t => do
  let (x,t) ← word (← take [.dot] t)
  let m ← method x
  if m = .size then return (⟨m,none,[]⟩,t)
  if let some t := take [.dot,.word "call",.lp] t then
    let (x,t) ← name t
    if let some t := take [.rp] t then return (⟨m,some x,[]⟩,t)
    let (args,t) ← items leaf .rp 16 (← take [.comma] t)
    return (⟨m,some x,args⟩,t)
  let (args,t) ← items leaf .rp 16 (← take [.lp] t)
  return (⟨m,none,args⟩,t)

def calls : Nat → Reader (List Call)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if (take [.dot] t).isNone then return ([],t)
    let (a,t) ← call t
    let (xs,t) ← calls n t
    return (a::xs,t)

def expr : Reader Expr := fun t => do
  let (v,t) ← base t
  let (xs,t) ← calls 32 t
  return (⟨v,xs⟩,t)

def effect : Reader Expr := fun t => do
  let (e,t) ← expr t
  match e.base with
  | .leaf (.localVar _) | .leaf (.proto _) | .construct .. =>
    guard (!e.calls.isEmpty)
    return (e,t)
  | _ => none

end Read
end JsProof.Test262.KeyedTable
