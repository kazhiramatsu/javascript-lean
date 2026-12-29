import Test262ArrayHighSyntax

/-!
The proxy path allows only source reads through slice. Ordinary receivers
may be edited repeatedly. Initializer and result assertions are parsed
independently and the entire statement sequence must be consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHigh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open ArrayReserve (Size)
set_option exponentiation.threshold 4096

namespace Read

def args : Nat → Reader (List Atom)
  | 0,_ => none
  | fuel+1,t => do
    if let some u := take [.rp,.semi] t then return ([],u)
    let (x,t) ← expression (← take [.comma] t)
    let (xs,t) ← args fuel t
    return (x::xs,t)

def literal : Nat → Reader (List Atom)
  | 0,_ => none
  | fuel+1,t => do
    if let some u := take [.rb] t then return ([],u)
    let (x,t) ← expression t
    if let some u := take [.rb] t then return ([x],u)
    let (xs,t) ← literal fuel (← take [.comma] t)
    return (x::xs,t)

def call (a : Initial) : Reader (Operation × List Atom) := fun t => do
  let (name,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  if let .proxy .. := a then guard (decide (name = "slice"))
  let method ← op name
  let (xs,t) ← args 9 (← take [.dot,.word "call",.lp,.word a.receiver] t)
  return ((method,xs),t)

def probe (a : Initial) : Reader Probe := fun t => do
  if let some t := take [.word "value"] t then return (.value,t)
  if let some t := take [.word "result",.dot,.word "length"] t then return (.resultSize,t)
  let .object _ := a | none
  if let some t := take [.word "arrayLike",.dot,.word "length"] t then
    return (.source lengthKey,t)
  if let some u := take [.word "arrayLike",.lb] t then
    let (k,u) ← digits u
    return (.source k,← take [.rb] u)
  let (k,t) ← digits t
  return (.has k,← take [.word "in",.word "arrayLike"] t)

def capture (t : Tokens) : Capture × Tokens :=
  if let some u := take (binding "result") t then (.result,u)
  else if let some u := take (binding "value") t then (.value,u)
  else (.discard,t)

def command (a : Initial) : Reader Command := fun t => do
  if let some t := take [.word "arrayLike",.dot,.word "length",.eq] t then
    let .object _ := a | none
    let (x,t) ← expression t
    return (.assign x,← take [.semi] t)
  if let some t := take (raises "TypeError") t then
    let ((m,xs),t) ← call a t
    return (.throws m xs,← finish (← take [.rc] t))
  if let some t := take same t then
    let (p,t) ← probe a t
    let (v,t) ← expression (← take [.comma] t)
    return (.check p v,← finish t)
  if let some t := take [.word "assert",.dot,.word "compareArray",.lp,.word "result",
      .comma,.lb] t then
    let (xs,t) ← literal 17 t
    return (.compare xs,← finish t)
  let (k,t) := capture t
  let ((m,xs),t) ← call a t
  return (.invoke m xs k,t)

def commands (a : Initial) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← command a t
    return c::(← commands a n t)

end Read

def Command.observes : Command → Bool
  | .compare _ | .check .. | .throws .. => true
  | _ => false

def parse (t : Tokens) : Option Script := do
  let (a,t) ← Read.start t
  let xs ← Read.commands a 32 t
  guard (xs.any Command.observes)
  return ⟨a,xs⟩
end JsProof.Test262.ArrayHigh
