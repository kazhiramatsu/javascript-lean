import Test262ArraySparseExitSyntax

/-!
The same spelling must be used for the stop constructor, the getter
and the catch. Each extra assertion reads the original array-like object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseExit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySearch (truncate toLength limit)

namespace Read

def assertion : Reader Probe := fun t => do
  let t ← take same t
  if let some t := take [.word "arrayLike",.dot,.word "length",.comma] t then
    let (s,t) ← power t
    return (.length s,← finish t)
  if let some t := take [.word "arrayLike",.lb] t then
    let (k,t) ← property t
    let (s,t) ← text (← take [.rb,.comma] t)
    return (.value k s,← finish t)
  let (k,t) ← property t
  let (x,t) ← word (← take [.word "in",.word "arrayLike",.comma] t)
  if x = "true" then return (.has k true,← finish t)
  guard (x == "false")
  return (.has k false,← finish t)

def assertions : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← assertion t
    return a::(← assertions n t)

def call (receiver : String) (m : Method) (t : Tokens) : Option Tokens := do
  let t ← take [.word "Array",.dot,.word "prototype",.dot] (← take (raises m.error) t)
  let t ← match m with
    | .flip => take [.word "reverse",.dot,.word "call",.lp,.word receiver] t
    | .prepend => take [.word "unshift",.dot,.word "call",.lp,.word receiver,.comma,.word "null"] t
  finish (← take [.rp,.semi,.rc] t)

end Read

def parse (t : Tokens) : Option Program := do
  let (s,t) ← Read.start t
  let checks ← Read.assertions 24 (← Read.call "arrayLike" s.method t)
  return ⟨s,checks⟩
end JsProof.Test262.ArraySparseExit
